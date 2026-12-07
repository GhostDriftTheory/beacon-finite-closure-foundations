#!/usr/bin/env python3
"""Exact finite-model diagnostics for a proposed finite-window / evidence / duty bridge.
Not a Lean proof or an industrial benchmark. Python stdlib only.
Public constants: ResponsibilityOS/CrossAssurance.lean, commit 911660d.
The midpoint-like witness operator and two norm-bound stress operators are separate.
"""
from itertools import product
from fractions import Fraction as F
from dataclasses import dataclass, replace
from functools import lru_cache
from pathlib import Path
from collections import deque
import argparse
import json
import re
import subprocess
import tempfile
import tomllib

if not __debug__:
    raise SystemExit("Verification requires assertions; do not use Python -O or PYTHONOPTIMIZE")

D, C = 38307648433896, 6304775962688
RHO = F(C, D)
TAIL = 2*RHO/(1-RHO)
assert TAIL < F(1,2) and 6*RHO+5 < 6 and 1/(1-RHO) < F(5,4)
# The Lean proof uses a coarser invariant 3 for the difference trajectory.
assert 3*RHO+2 <= 3 and 3*RHO < F(1,2)
MATRICES = {
    'public_witness': ((0,-3981933125),(-3981933125,0)),
    'stress_signed_diagonal': ((C,0),(0,-C)),
    'stress_rotation': ((0,-C),(C,0)),
}
BITS = tuple(product(range(2), repeat=3))
PAIRS = tuple(product(range(2),repeat=2))
MODES = (1,0)  # allowed latest sum, corresponding thresholds 1.5 and 0.5
SCOPES = ('first','current','prefix')

def norm(x): return max(map(abs,x))
def diff(x,y): return tuple(a-b for a,b in zip(x,y))
def step(m,x,u,den):
    return tuple(sum(m[i][j]*x[j] for j in range(2))+D*den*u[i] for i in range(2))

def trajectory_checks(depth=5):
    result = {}
    for name,m in MATRICES.items():
        assert max(sum(map(abs,row)) for row in m) <= C
        count = 0
        def visit(x,na,nc,den,n,good):
            nonlocal count
            if n == depth: return
            for a,b,c in BITS:
                y = step(m,x,(3+b+c,3+a),den)
                ya = step(m,na,(3+b+c,3),den)
                yc = step(m,nc,(3,3+a),den)
                d = den*D
                assert norm(y) <= 6*d
                assert 4*norm(diff(y,ya)) <= 5*d
                # Independently test the exact bound used by the Lean bridge.
                old_delta=diff(x,nc); new_delta=diff(y,yc)
                assert norm(old_delta)<=3*den
                residual=tuple(new_delta[i]-d*(b+c if i==0 else 0) for i in range(2))
                assert 2*norm(residual)<d
                for j,mode in enumerate(MODES):
                    actual = 2*norm(diff(y,yc)) <= (2*mode+1)*d
                    assert actual == (b+c <= mode)
                    assert F(norm(diff(y,yc)),d) <= b+c+TAIL
                    assert F(norm(diff(y,yc)),d) >= max(0,b+c-TAIL)
                count += 1
                visit(y,ya,yc,d,n+1,good)
        for init in ((4,-4),(-4,4),(0,0)):
            visit(init,init,init,1,0,True)
        result[name]=count
    return result

# Two-step worlds, the joint evidence domain is *not* a product after evidence.
WORLDS = tuple(product(range(4),repeat=2))
ALL = (1<<len(WORLDS))-1

def wmask(pred): return sum(1<<i for i,w in enumerate(WORLDS) if pred(w))

def analytical_target(w,mode,scope):
    a,b = (sum(PAIRS[x])<=mode for x in w)
    return {'first':a,'current':b,'prefix':a and b}[scope]

def raw_target(w,mode,scope):
    # Independently compute actual and no-cyber states (two exact physical steps).
    m=MATRICES['public_witness']; x=y=(0,0); den=1; v=[]
    for j in w:
        a,b=PAIRS[j]
        x=step(m,x,(3+a+b,4),den)
        y=step(m,y,(3,4),den)
        den*=D
        v.append(2*norm(diff(x,y)) <= (2*mode+1)*den)
    return {'first':v[0],'current':v[1],'prefix':all(v)}[scope]

GOOD={(m,s):wmask(lambda w:analytical_target(w,m,s)) for m in MODES for s in SCOPES}
RAW={(m,s):wmask(lambda w:raw_target(w,m,s)) for m in MODES for s in SCOPES}
assert GOOD==RAW

EVIDENCE = {
    'early.c1=0': wmask(lambda w: PAIRS[w[0]][0]==0),
    'early.c2=0': wmask(lambda w: PAIRS[w[0]][1]==0),
    'early.exclusive': wmask(lambda w: sum(PAIRS[w[0]])<=1),
    'late.c1=0': wmask(lambda w: PAIRS[w[1]][0]==0),
    'late.c2=0': wmask(lambda w: PAIRS[w[1]][1]==0),
    'late.exclusive': wmask(lambda w: sum(PAIRS[w[1]])<=1),
    'same_pairs': wmask(lambda w:w[0]==w[1]),
}
NAMES=tuple(EVIDENCE); E=tuple(EVIDENCE.values()); FULL=(1<<len(E))-1

def bit(*names): return sum(1<<NAMES.index(n) for n in names)

def compatible(mask):
    w=ALL
    for i,e in enumerate(E):
        if mask&(1<<i): w &= e
    return w

def status(w,good):
    if not w: return 'INCONSISTENT'
    if not w&~good: return 'PASS'
    if not w&good: return 'FAIL'
    return 'HOLD'

def minimal_hitting_sets(good):
    # This is derived from the analytical finite-window predicate, not raw trajectories.
    # Every counterexample must be excluded by some retained evidence.
    exclusions=[sum(1<<j for j,e in enumerate(E) if not e&(1<<i))
                for i in range(len(WORLDS)) if not good&(1<<i)]
    ans=[]
    for k in sorted(range(FULL+1),key=lambda x:(x.bit_count(),x)):
        if all(k&b for b in exclusions) and not any(k&a==a for a in ans): ans.append(k)
    return tuple(ans)
SUPPORTS={q:minimal_hitting_sets(g) for q,g in GOOD.items()}

def compiled(mask,mode,scope):
    w=compatible(mask)
    if not w: return 'INCONSISTENT'
    if any(mask&s==s for s in SUPPORTS[mode,scope]): return 'PASS'
    # Non-authorization: distinguish proven incompatibility from mixed possibilities.
    if not w&GOOD[mode,scope]: return 'FAIL'
    return 'HOLD'

def direct(mask,mode,scope): return status(compatible(mask),RAW[mode,scope])

def projection(w,j): return sum(1<<i for i in range(4) if any(w&(1<<k) and z[j]==i for k,z in enumerate(WORLDS)))

def evidence_checks():
    evals=0; changes=0; proof_lost=0; alternate=0
    for m in MODES:
        for s in SCOPES:
            for k in range(FULL+1):
                assert compiled(k,m,s)==direct(k,m,s);evals+=1
                for l in range(FULL+1):
                    if l&k!=l: continue # pure withdrawal
                    assert compiled(l,m,s)==direct(l,m,s)
                    assert not (direct(k,m,s)!='PASS' and direct(l,m,s)=='PASS')
                    if compiled(k,m,s)=='PASS':
                        surviving=[x for x in SUPPORTS[m,s] if x&l==x]
                        assert (compiled(l,m,s)=='PASS')==bool(surviving)
                        proof_lost+=not bool(surviving)
                        alternate+=bool(surviving) and l!=k and any(x&k==x and x&l!=x for x in SUPPORTS[m,s])
                    changes+=1
    # All joint subsets of 16 worlds, including empty, in both policy modes.
    joint=0; lost_fail=0
    for w in range(ALL+1):
        p0,p1=projection(w,0),projection(w,1)
        rectangle=wmask(lambda z:bool(p0&(1<<z[0]) and p1&(1<<z[1])))
        for m in MODES:
            cur=GOOD[m,'current'];pre=GOOD[m,'prefix']
            assert status(w,cur)==status(rectangle,cur)
            assert (status(w,pre)=='PASS')==(status(rectangle,pre)=='PASS')
            if status(w,pre)=='FAIL' and status(rectangle,pre)=='HOLD': lost_fail+=1
            joint+=1
    k=bit('early.c1=0','same_pairs');l=bit('early.c1=0','late.c1=0')
    assert projection(compatible(k),1)==projection(compatible(l),1)
    assert compiled(k,1,'current')==compiled(l,1,'current')=='PASS'
    remove=bit('early.c1=0')
    assert compiled(k&~remove,1,'current')=='HOLD'
    assert compiled(l&~remove,1,'current')=='PASS'
    # Inconsistency: c1=0 and c1=1 on the same step, not vacuous success.
    impossible=EVIDENCE['late.c1=0']&wmask(lambda w:PAIRS[w[1]][0]==1)
    assert status(impossible,GOOD[1,'current'])=='INCONSISTENT'
    return {'evidence_evaluations':evals,'pure_withdrawal_pairs':changes,'pass_lost_cases':proof_lost,
            'alternative_support_survived_cases':alternate,'joint_world_set_checks':joint,
            'correlation_lost_definite_path_fail':lost_fail,
            'minimal_supports':{f'{m}:{s}':[[NAMES[i] for i in range(len(E)) if x&(1<<i)] for x in ss] for (m,s),ss in SUPPORTS.items()},
            'old_evidence_counterexample': {'same_current_projection':True,'after_early_evidence_withdrawal':['HOLD','PASS']}}

# Minimal lifecycle example. The accepted event log is intentionally retained.
# Review duties are keyed by (policy, scope, creation revision); no automatic closing.
# Closure authorization tokens are abstract exact tuples, not cryptographic authentication.
# Required scopes include the historical first step and full prefix in this policy.
@dataclass(frozen=True,order=True)
class Duty:
    mode:int
    scope:str
    created:int
    owner:str
    @property
    def key(self): return (self.mode,self.scope,self.created)
@dataclass(frozen=True)
class State:
    revision:int=0
    mode:int=1
    mask:int=FULL
    owner:str='A'
    open:tuple=()
    closed:tuple=()
    # All credentials are bound to revision + mode + owner; clearing on every mutation is conservative.
    credentials:tuple=()

def packet(s): return (s.revision,s.mode,s.mask,s.owner,tuple(compiled(s.mask,s.mode,q) for q in SCOPES))
def verify(s,p): return packet(s)==p

def enroll(s):
    outstanding={(d.mode,d.scope) for d in s.open}
    new=[Duty(s.mode,q,s.revision,s.owner) for q in SCOPES if compiled(s.mask,s.mode,q)!='PASS' and (s.mode,q) not in outstanding]
    return replace(s,open=tuple(sorted(s.open+tuple(new))))

def close_token(s,d): return ('close',s.revision,d.key,d.owner,s.mode)
def transfer_token(s,target): return ('transfer',s.revision,s.owner,target,tuple((d.key,d.owner) for d in s.open))

def change(s,event,arg=None,token=None):
    if event=='credential':
        if arg not in ('authority','execution','effect'): return None
        if token!=('trusted',s.revision,s.mode,s.owner,arg): return None
        return replace(s,credentials=tuple(sorted(set(s.credentials+(arg,)))))
    t=replace(s,revision=s.revision+1,credentials=())
    if event=='withdraw': t=replace(t,mask=s.mask&~arg)
    elif event=='restore': t=replace(t,mask=s.mask|arg)
    elif event=='rules':
        if arg not in MODES: return None
        t=replace(t,mode=arg)
    elif event=='transfer':
        if token!=transfer_token(s,arg):return None
        t=replace(t,owner=arg,open=tuple(replace(d,owner=arg) for d in s.open))
    elif event=='close':
        d=next((d for d in s.open if d.key==arg),None)
        if d is None or token!=close_token(s,d): return None
        # The original policy and scope must be re-proved; a weaker current rule is not enough.
        if compiled(s.mask,d.mode,d.scope)!='PASS':return None
        t=replace(t,open=tuple(x for x in s.open if x.key!=arg),closed=s.closed+((d,s.revision,token,s.mask),))
    else: return None
    return enroll(t)

def finalized(s,p):
    return verify(s,p) and not s.open and all(x=='PASS' for x in p[-1]) and set(s.credentials)=={'authority','execution','effect'}

def independent_invariants(old,new):
    assert new.closed[:len(old.closed)]==old.closed
    old_keys={d.key for d in old.open}; open_keys={d.key for d in new.open}
    closed_keys={record[0].key for record in new.closed[len(old.closed):]}
    assert old_keys <= open_keys|closed_keys
    assert not open_keys&{r[0].key for r in new.closed}
    for d,revision,token,mask in new.closed[len(old.closed):]:
        assert d in old.open and revision==old.revision and token==close_token(old,d)
        assert direct(mask,d.mode,d.scope)=='PASS'
    for q in SCOPES:
        assert compiled(new.mask,new.mode,q)==direct(new.mask,new.mode,q)
        if direct(new.mask,new.mode,q)!='PASS':assert any(d.mode==new.mode and d.scope==q for d in new.open)
    assert not finalized(new,packet(new)) or (not new.open and all(direct(new.mask,new.mode,q)=='PASS' for q in SCOPES))

def lifecycle_checks():
    edges=0;rejected=0; stale=0
    def take(s,event,arg=None,token=None):
        nonlocal edges,rejected,stale
        t=change(s,event,arg,token)
        if t is None: rejected+=1;return None
        independent_invariants(s,t);edges+=1
        if t.revision!=s.revision:
            assert not verify(t,packet(s));stale+=1
        return t
    # Exhaust all 128 evidence subsets, either policy, one-event removal/addition,
    # policy switch, authorization-preserving transfer, and all possible duty closures.
    for mask in range(FULL+1):
        for mode in MODES:
            s=enroll(State(mode=mode,mask=mask))
            for i in range(len(E)):
                take(s,'withdraw',1<<i);take(s,'restore',1<<i)
            take(s,'rules',1-mode)
            take(s,'transfer','B',transfer_token(s,'B'))
            assert take(s,'transfer','B',('bad',)) is None
            for d in s.open:
                assert take(s,'close',d.key,close_token(s,d)) is None
                assert take(s,'close',d.key,('bad',)) is None
    # Exhaust all short evidence/rule/transfer histories in a fixed 9-event alphabet.
    def visit(s,depth):
        if not depth:return
        events=[('withdraw',bit(n),None) for n in ('late.c1=0','late.c2=0','late.exclusive','same_pairs')]
        events += [('restore',bit(n),None) for n in ('late.c1=0','late.c2=0','same_pairs')]
        events += [('rules',1-s.mode,None),('transfer','B' if s.owner=='A' else 'A',transfer_token(s,'B' if s.owner=='A' else 'A'))]
        for ev,a,tok in events:
            nxt=take(s,ev,a,tok);assert nxt is not None;visit(nxt,depth-1)
    visit(State(),4)
    # End-to-end scenario: alternative proof, withdrawal, transfer, restoration,
    # explicit authorized close, credentials, threshold change, historical replay.
    s=State(); trace=[]
    def log(label): trace.append({'event':label,'revision':s.revision,'policy':s.mode,'owner':s.owner,'verdicts':dict(zip(SCOPES,packet(s)[-1])),'open':[list(d.key)+[d.owner] for d in s.open],'closed':len(s.closed),'finalized':finalized(s,packet(s))})
    log('initial')
    s=take(s,'withdraw',bit('late.c1=0','late.c2=0','late.exclusive'));log('late evidence lost; early+link survives');assert not s.open
    s=take(s,'withdraw',bit('same_pairs'));log('last support lost');assert len(s.open)==2
    assert take(s,'transfer','B',('bad',)) is None
    s=take(s,'transfer','B',transfer_token(s,'B'));log('authorized transfer')
    s=take(s,'restore',bit('late.c1=0'));log('proof restored, duties still open');assert len(s.open)==2
    for d in tuple(s.open): s=take(s,'close',d.key,close_token(s,d))
    log('explicit duty closure');assert not s.open and not finalized(s,packet(s))
    for cred in ('authority','execution'):
        s=take(s,'credential',cred,('trusted',s.revision,s.mode,s.owner,cred))
    log('missing effect');assert not finalized(s,packet(s))
    s=take(s,'credential','effect',('trusted',s.revision,s.mode,s.owner,'effect'));log('effect verified');assert finalized(s,packet(s))
    old_packet=packet(s);old_closed=s.closed
    s=take(s,'rules',0);log('stricter rule');assert len(s.open)==2 and not verify(s,old_packet) and s.closed==old_closed
    s=take(s,'restore',bit('late.c2=0'));log('new rule proved, duties remain')
    for d in tuple(s.open):s=take(s,'close',d.key,close_token(s,d))
    log('new rule duties closed')
    s=take(s,'withdraw',bit('late.c1=0'));log('later withdrawal creates new duties');assert len(s.open)==2 and len(s.closed)==4
    # Old duties cannot be closed merely by adopting a weaker policy.
    t=enroll(State(mode=0,mask=bit('early.c1=0','early.c2=0','late.c1=0')))
    d=next(x for x in t.open if x.scope=='current')
    t=take(t,'rules',1);assert direct(t.mask,1,'current')=='PASS'
    assert take(t,'close',d.key,close_token(t,d)) is None
    return {'accepted_transitions_checked':edges,'rejected_events_checked':rejected,'stale_packets_rejected':stale,'end_to_end_trace':trace}

def window_checks():
    # Error enclosure includes persistent observation/model error; exact rational calculation.
    # Uniform sufficient condition 2*L*radius < gamma for interval certificate completeness.
    def rad(k,d,eta):return RHO**k*d+eta*(1-RHO**k)/(1-RHO)
    rows=[]
    for gamma,eta in [(F(1,10),F(0)),(F(1,10),F(1,100)),(F(1,10),F(1,20)),(F(1,100),F(0)),(F(1,100),F(1,1000))]:
        k=next((i for i in range(100) if 2*rad(i,12,eta)<gamma),None)
        if k is None: assert 2*eta/(1-RHO)>=gamma
        else: assert k==0 or 2*rad(k-1,12,eta)>=gamma
        rows.append({'gamma':str(gamma),'eta':str(eta),'k':k,'floor':float(2*eta/(1-RHO))})
    return rows


def generic_support_checks():
    # Independently exhaust three worlds, three arbitrary evidence predicates,
    # every Boolean claim, every live subset. No consistency premise.
    n=3; m=3; allw=(1<<n)-1; allk=(1<<m)-1
    def no_supports(e,target):
        edges=[sum(1<<j for j,v in enumerate(e) if not v&(1<<i))
               for i in range(n) if target&(1<<i)]
        out=[]
        for k in sorted(range(allk+1),key=lambda x:(x.bit_count(),x)):
            if all(k&edge for edge in edges) and not any(k&a==a for a in out):out.append(k)
        return tuple(out)
    def active(k,ss):return any(k&a==a for a in ss)
    forward={}; reverse={}; checks=0; contradiction=0
    for e in product(range(allw+1),repeat=m):
        for g in range(allw+1):
            a=no_supports(e,g); b=no_supports(e,allw^g)
            outputs=[]
            for k in range(allk+1):
                w=allw
                for i,v in enumerate(e):
                    if k&(1<<i):w&=v
                ng,nb=active(k,a),active(k,b)
                ans='INCONSISTENT' if ng and nb else 'FAIL' if ng else 'PASS' if nb else 'HOLD'
                assert ans==status(w,g)
                checks+=1;contradiction+=ans=='INCONSISTENT';outputs.append(ans)
            sig=(a,b);out=tuple(outputs)
            assert forward.setdefault(sig,out)==out
            assert reverse.setdefault(out,sig)==sig
    return {'evaluations':checks,'inconsistent_cases':contradiction,
            'distinct_withdrawal_response_functions':len(reverse),
            'canonical_antichain_pairs':len(forward),'canonical_iff_response_function':True}


def changing_window_counterexample():
    # Fixed physical dynamics; old rule is last-symbol decidable, new rule is not.
    def replay(word):
        x=F(0)
        for a in word:x=RHO*x+(1-RHO)*a
        return x
    a,b=(0,0),(1,0)
    xa,xb=replay(a),replay(b)
    assert a[-1:]==b[-1:]
    assert xa<=F(1,2) and xb<=F(1,2)
    assert xa<=RHO/2<xb
    # For the new threshold, the last two bits are sufficient uniformly on [0,1].
    for w in product(range(2),repeat=2):
        lo=replay(w); hi=lo+RHO**2
        assert hi<=RHO/2 or lo>RHO/2
    return {'same_last_symbol':True,'old_threshold':str(F(1,2)),
            'new_threshold':str(RHO/2),'states':[str(xa),str(xb)],
            'old_verdicts':['PASS','PASS'],'new_verdicts':['PASS','FAIL'],
            'two_symbol_window_sufficient':True}

def finite_realizer_checks():
    # All 3-state, 2-event deterministic Boolean-output machines. Compare
    # partition refinement to distinguishing words of length <= n-1.
    n=3; states=tuple(range(n)); events=(0,1)
    words=[w for k in range(n) for w in product(events, repeat=k)]
    checks=0; bad_reports=0; good_reports=0
    for cells in product(states, repeat=n*len(events)):
        step=lambda s,a:cells[2*s+a]
        for outputs in product((0,1),repeat=n):
            def run(s,w):
                for a in w:s=step(s,a)
                return outputs[s]
            sig=[tuple(run(s,w) for w in words) for s in states]
            def normalize(keys):
                table={};return tuple(table.setdefault(k,len(table)) for k in keys)
            p=normalize(outputs)
            while True:
                q=normalize([(p[s], *(p[step(s,a)] for a in events)) for s in states])
                if q==p:break
                p=q
            assert p==normalize(sig)
            for obs in product(states, repeat=n):
                sep=all(obs[i]!=obs[j] or sig[i]==sig[j] for i in states for j in states)
                dec={};conflict=False
                for i in states:
                    if obs[i] in dec and dec[obs[i]]!=p[i]: conflict=True
                    dec[obs[i]]=p[i]
                assert sep==(not conflict)
                if sep:
                    reps={p[s]:s for s in states}
                    assert all(outputs[reps[p[s]]]==outputs[s] for s in states)
                    assert all(p[step(reps[p[s]],a)]==p[step(s,a)] for s in states for a in events)
                    good_reports+=1
                else:bad_reports+=1
                checks+=1
    return {'machines':3**6*2**3,'report_functions_checked':checks,'exact_report_cases':good_reports,'ambiguous_report_cases':bad_reports}


def control_fixture_checks():
    """Independent finite diagnostics for Lifecycle.Control, not the lineage archive.

    State fields are direct observation, alternative observation, duty latch, owner.
    Numerical truth is computed from the actual one-step difference (c, 0),
    rather than supplied by the analytical classifier c <= 1.
    """
    states = tuple(product((False, True), repeat=4))
    events = tuple((name, None, None) for name in (
        'withdrawDirect', 'withdrawAlternative', 'restoreDirect', 'restoreAlternative'
    )) + tuple((name, authorization, owner)
        for name in ('closeAt', 'handoff')
        for authorization, owner in product((False, True), repeat=2))
    worlds = (0, 1, 2)

    def verdict(s):
        possible = [c for c in worlds if (not s[0] or c <= 1) and (not s[1] or c == 0)]
        actual_good = [2 * norm((c, 0)) <= 3 for c in possible]
        assert possible  # c=0 is a concrete consistent trajectory in this fixture.
        return 'PASS' if all(actual_good) else 'FAIL' if not any(actual_good) else 'HOLD'

    def transition(s, event):
        direct, alternative, duty, owner = s
        name, authorization, recipient = event
        if name == 'withdrawDirect': direct = False
        elif name == 'withdrawAlternative': alternative = False
        elif name == 'restoreDirect': direct = True
        elif name == 'restoreAlternative': alternative = True
        elif name == 'closeAt':
            if authorization and recipient == owner and verdict(s) == 'PASS': duty = False
        elif name == 'handoff':
            if authorization: owner = recipient
        else: raise AssertionError(name)
        intermediate = (direct, alternative, duty, owner)
        return (direct, alternative, duty or verdict(intermediate) != 'PASS', owner)

    def output(s): return (verdict(s), s[2], s[3])

    table = {(s, a): transition(s, a) for s in states for a in events}
    assert len(table) == 192
    for (s, a), t in table.items():
        name, authorized, recipient = a
        assert t in states
        assert verdict(t) == 'PASS' or t[2]
        legal_close = name == 'closeAt' and authorized and recipient == s[3] and verdict(s) == 'PASS'
        if s[2] and not legal_close: assert t[2]
        if legal_close: assert not t[2]
        if name.startswith('restore') and s[2]: assert t[2]
        assert t[3] == (recipient if name == 'handoff' and authorized else s[3])
        if verdict(t) == 'PASS':
            for c in worlds:
                if (not t[0] or c <= 1) and (not t[1] or c == 0):
                    assert 2 * norm((c, 0)) <= 3

    # Partition refinement gives the future-response equivalence, independently
    # checked by a pair-automaton search for distinguishing event words.
    def normalize(keys):
        codes = {}
        return tuple(codes.setdefault(k, len(codes)) for k in keys)
    index = {s: i for i, s in enumerate(states)}
    partition = normalize(output(s) for s in states)
    rounds = 0
    while True:
        refined = normalize((partition[i], tuple(partition[index[table[s, a]]] for a in events))
                            for i, s in enumerate(states))
        if refined == partition: break
        partition = refined
        rounds += 1
    def distinguish(s, t):
        frontier = deque([(s, t, ())]); seen = {(s, t)}
        while frontier:
            u, v, word = frontier.popleft()
            if output(u) != output(v): return word
            for a in events:
                pair = table[u, a], table[v, a]
                if pair not in seen:
                    seen.add(pair); frontier.append((*pair, word + (a,)))
        return None
    longest = 0
    for s in states:
        for t in states:
            word = distinguish(s, t)
            assert (word is None) == (partition[index[s]] == partition[index[t]])
            if word is not None: longest = max(longest, len(word))
    assert len(set(partition)) == 16
    # Same present answer can hide a difference exposed by later withdrawal.
    s, t = (True, False, False, False), (False, True, False, False)
    assert output(s) == output(t)
    assert output(table[s, events[0]]) != output(table[t, events[0]])
    # A nuisance counter is omitted from the report and never enters the output
    # or projected transition. These are checks of explicit finite samples;
    # the universal statement is the Lean control_future theorem.
    nuisance_samples = (0, 1, 10**100)
    for s in states:
        for a in events:
            for counter in nuisance_samples:
                expanded_next = (table[s, a], counter + 1)
                assert output(expanded_next[0]) == output(table[s, a])

    s = (True, True, False, False)
    trace = []
    scenario = (
        ('withdrawDirect', None, None),
        ('withdrawAlternative', None, None),
        ('handoff', True, True),
        ('restoreDirect', None, None),
        ('closeAt', False, True),
        ('closeAt', True, False),
        ('closeAt', True, True),
    )
    expected = (('PASS', False, False), ('HOLD', True, False),
                ('HOLD', True, True), ('PASS', True, True),
                ('PASS', True, True), ('PASS', True, True), ('PASS', False, True))
    for a, answer in zip(scenario, expected):
        s = table[s, a]
        assert output(s) == answer
        trace.append({'event': list(a), 'output': list(answer)})
    return {'states': len(states), 'events': len(events), 'transitions': len(table),
            'state_pairs': len(states)**2, 'future_equivalence_classes': len(set(partition)),
            'refinement_rounds': rounds, 'max_distinguishing_word_length': longest,
            'nuisance_counter_samples': len(nuisance_samples),
            'scope': 'finite operational latch; full responsibility archive is separate',
            'trace': trace}


ROOT = Path(__file__).resolve().parent
PINNED_REVISION = '911660d57f20ae9a38605120375b8ca58713a096'
PINNED_URL = 'https://github.com/GhostDriftTheory/responsibility-os-foundations.git'
DEPENDENCY_NAME = 'responsibility-os-mathematical-foundations'
ALLOWED_AXIOMS = frozenset(('propext', 'Classical.choice', 'Quot.sound'))


def command(*args):
    completed = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, check=False)
    if completed.returncode:
        raise RuntimeError(f'Command failed ({completed.returncode}): {args!r}\n{completed.stdout}')
    return completed.stdout


def lean_code(text):
    """Remove nested Lean comments and strings, retaining line positions."""
    out = []; i = 0; depth = 0; in_string = False
    while i < len(text):
        pair = text[i:i+2]
        if depth:
            if pair == '/-': depth += 1; out.extend('  '); i += 2
            elif pair == '-/': depth -= 1; out.extend('  '); i += 2
            else: out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif in_string:
            if text[i] == '\\' and i+1 < len(text): out.extend('  '); i += 2
            elif text[i] == '"': in_string = False; out.append(' '); i += 1
            else: out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif pair == '/-': depth = 1; out.extend('  '); i += 2
        elif pair == '--':
            j = text.find('\n', i)
            if j < 0: j = len(text)
            out.extend(' ' * (j-i)); i = j
        elif text[i] == '"': in_string = True; out.append(' '); i += 1
        else: out.append(text[i]); i += 1
    if depth or in_string: raise RuntimeError('Unterminated Lean comment or string')
    return ''.join(out)


def source_and_pin_checks():
    config = tomllib.loads((ROOT/'lakefile.toml').read_text())
    requirements = config.get('require', [])
    assert len(requirements) == 1, 'Expected exactly one pinned dependency'
    req = requirements[0]
    assert req['name'] == DEPENDENCY_NAME and req['git'] == PINNED_URL
    assert req['rev'] == PINNED_REVISION
    assert (ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.19.0'
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    packages = manifest['packages']
    assert len(packages) == 1
    package = packages[0]
    assert package['type'] == 'git' and package['url'] == PINNED_URL
    assert package['rev'] == package['inputRev'] == PINNED_REVISION
    assert package['name'].strip('«»') == DEPENDENCY_NAME
    dependency = ROOT/'.lake'/'packages'/DEPENDENCY_NAME
    assert dependency.is_dir(), 'Run lake update before the source audit'
    assert command('git', '-C', str(dependency), 'rev-parse', 'HEAD').strip() == PINNED_REVISION
    assert not command('git', '-C', str(dependency), 'status', '--porcelain').strip(), 'Dependency checkout changed'
    files = []
    for base in (ROOT, dependency):
        files.extend(p for p in base.rglob('*.lean')
                     if not any(part in ('.lake', '.git') for part in p.relative_to(base).parts))
    forbidden = re.compile(r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|ofReduceBool|ofReduceNat)\b|debug\.skipKernelTC')
    for path in files:
        code = lean_code(path.read_text())
        match = forbidden.search(code)
        if match:
            line = code.count('\n', 0, match.start())+1
            raise AssertionError(f'Forbidden proof escape in {path.relative_to(ROOT)}:{line}: {match.group()}')
    assert ROOT/'BeaconFiniteClosure.lean' in files
    return {'source_files_checked': len(files), 'toolchain': 'leanprover/lean4:v4.19.0',
            'dependency_revision': PINNED_REVISION}


AXIOM_AUDIT = r"""import Lean
import BeaconFiniteClosure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut skipped := 0
  let mut used : Array Name := #[]
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[index.toNat]!
    if moduleName == `BeaconFiniteClosure || (`ResponsibilityOS).isPrefixOf moduleName then
      if info.isUnsafe then
        skipped := skipped + 1
        continue
      count := count + 1
      for ax in (← collectAxioms name) do
        unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
          throwError "unapproved axiom {ax} in declaration {name}"
        unless used.contains ax do used := used.push ax
  if count == 0 then throwError "audit found no project or dependency declarations"
  logInfo m!"AUDIT_DECLARATIONS={count}; RUNTIME_ONLY={skipped}; ALLOWED_AXIOMS={used.qsort Name.lt |>.toList}"
"""


def audit():
    result = source_and_pin_checks()
    version = command('lake', 'env', 'lean', '--version').strip()
    assert 'version 4.19.0,' in version
    output = command('lake', 'env', 'lean', '-DwarningAsError=true', 'BeaconFiniteClosure.lean')
    code = lean_code((ROOT/'BeaconFiniteClosure.lean').read_text())
    expected = set(re.findall(r'#print\s+axioms\s+([\w.]+)', code))
    assert expected, 'No central theorem audits found'
    found = {}
    for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", output):
        found[match[1]] = {a.strip() for a in match[2].split(',') if a.strip()}
    for match in re.finditer(r"'([^']+)' does not depend on any axioms", output):
        found[match[1]] = set()
    assert expected <= found.keys(), f'Missing audits: {expected-found.keys()}'
    for name, axioms in found.items():
        assert axioms <= ALLOWED_AXIOMS, f'Unapproved axioms for {name}: {axioms-ALLOWED_AXIOMS}'
    # Temporary checking code adds no theorem or axiom to the delivered project.
    # Audits every kernel-safe declaration from local and imported upstream modules,
    # including private declarations, not just the central list. Lean compiler
    # runtime-only helpers (ConstantInfo.isUnsafe) cannot occur in kernel proofs;
    # exclude those helpers and report their count. Source-level unsafe is banned.
    with tempfile.TemporaryDirectory(prefix='beacon-axiom-audit-') as directory:
        path = Path(directory)/'BeaconAxiomAudit.lean'
        path.write_text(AXIOM_AUDIT)
        full_output = command('lake', 'env', 'lean', '-DwarningAsError=true', str(path))
    match = re.search(r'AUDIT_DECLARATIONS=(\d+); RUNTIME_ONLY=(\d+); ALLOWED_AXIOMS=\[([^]]*)\]', full_output)
    assert match, full_output
    result.update({'lean_version': version, 'central_theorems_audited': len(expected),
                   'all_kernel_safe_project_and_imported_upstream_declarations_audited': int(match[1]),
                   'compiler_generated_runtime_only_declarations_excluded': int(match[2]),
                   'axiom_allowlist': sorted(ALLOWED_AXIOMS),
                   'actual_axioms_used': [x.strip() for x in match[3].split(',') if x.strip()],
                   'status': 'source, pin, and transitive axiom audits passed'})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check-sources', action='store_true', help='Check pinned dependency and proof escape policy')
    mode.add_argument('--audit', action='store_true', help='Check source/pins and transitive axioms after lake build')
    args = parser.parse_args()
    if args.check_sources or args.audit:
        print(json.dumps(audit() if args.audit else source_and_pin_checks(), indent=2))
        return
    result={'rho':str(RHO),'rho_decimal':float(RHO),'tail':float(TAIL),'strict_separation_margin':float(F(1,2)-TAIL),
            'trajectory_node_checks':trajectory_checks(),'window_examples':window_checks(),
            'evidence':evidence_checks(),'general_support':generic_support_checks(),'changed_window':changing_window_counterexample(),'lifecycle':lifecycle_checks(),'finite_realizer':finite_realizer_checks(),'control_fixture':control_fixture_checks(),
            'status':'all assertions passed','scope':'conditional finite synthetic diagnostics; not Lean or industrial evidence'}
    print(json.dumps(result,ensure_ascii=False,indent=2))
if __name__=='__main__':main()
