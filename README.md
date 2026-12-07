# Beacon × Finite Closure — Mathematical Foundations

[![Verify foundations](https://github.com/GhostDriftTheory/beacon-finite-closure-foundations/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/GhostDriftTheory/beacon-finite-closure-foundations/actions/workflows/verify.yml)

**AI Assurance, Inc. / 株式会社AIアシュアランス**

A formalized mathematical framework for finite assurance, evidence revision, and responsibility continuity. A fixed judgment origin identifies the context; certified bounds determine which observations suffice for a specified guarantee; checked transitions preserve the associated obligations.

**Verification status.** Prepared and checked locally with Lean **4.19.0**, a fixed dependency revision, source and transitive-axiom audits, and independent Python diagnostics. The included GitHub Actions workflow reproduces these checks. A remote GitHub Actions run has **not** been performed for this package. The commands below are the reproducible verification procedure.

**Research positioning.** The contribution is a checked quantitative-to-semantic-to-responsibility construction built on established mathematics. Its potential novelty at the framework level is assessed, with close alternatives and explicit limitations, in [§8](#8-relationship-to-existing-mathematical-theories-and-potential-framework-level-novelty).

## 1. What this repository establishes

The development has an independently defined semantic model, a necessary-and-sufficient realization theorem, executable constructions, numerical bridge theorems, responsibility-preservation theorems, and explicit counterexamples. Together these provide a concrete mathematical framework whose claims can be inspected and checked.

The central characterization is:

> For a nonempty reference state space, an exact finite realization exists if and only if there are finitely many distinguishable future response profiles and the observation interface does not identify different profiles.

This is a theorem about a specified class of operational semantics. It is not a universal necessary-and-sufficient test for whether any research program counts as mathematics. The framework is developed inside Lean's existing logic and builds on established mathematics. Its project-specific contribution is the checked connection from concrete Beacon bounds to evidence-sensitive judgments and the preservation of resulting responsibility obligations.

All definitions and proofs are in [BeaconFiniteClosure.lean](BeaconFiniteClosure.lean), under `BeaconFiniteClosure`; lifecycle declarations are under `BeaconFiniteClosure.Lifecycle`. The dependency is [Responsibility OS — Mathematical Foundations](https://github.com/GhostDriftTheory/responsibility-os-foundations/tree/911660d57f20ae9a38605120375b8ca58713a096). The imported results are used directly and credited as dependencies.

## 2. Reproduce the verification

Requirements: **Lean 4.19.0 and Lake**, **Python 3.11 or newer**, and Git. Python uses only its standard library. The Lean dependency uses Lean/Std; this package does not add Mathlib.

From the repository root, run:

```bash
lake update
python3 verify.py --check-sources
lake build --wfail
python3 verify.py --audit
python3 verify.py
```

`lean-toolchain` pins `leanprover/lean4:v4.19.0`. The dependency is pinned to the full commit:

```text
911660d57f20ae9a38605120375b8ca58713a096
```

The checked-in `lake-manifest.json` records the resolved dependency. CI rejects a change to the toolchain, Lake configuration, or manifest during resolution. Both audit modes check the expected revision and an unchanged dependency checkout.

`--check-sources` scans the project and dependency Lean sources for proof escapes, including `sorry`, `admit`, newly declared axioms, source-level `unsafe`, native-evaluation proof shortcuts, and disabled kernel checks. Comments and string literals are excluded from this scan.

`--audit` rechecks the main file with warnings rejected, checks its selected declaration audits, and inspects the transitive axioms of **every kernel-safe declaration originating in the main module or imported `ResponsibilityOS` modules**, including private declarations. The only allowed axioms are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. Compiler-generated runtime-only unsafe helpers are excluded and counted; such helpers cannot serve as kernel proof terms. Source-level unsafe declarations remain forbidden. This is an audit of proof dependencies, not an absolute consistency proof of Lean or its trusted implementation.

The final Python command prints its results as JSON. It runs exact finite diagnostics for trajectories, evidence support, withdrawal, rule changes, obligation handling, finite realizers, and the concrete control machine. These are independently useful checks of declared synthetic models; the universal mathematical claims rest on the Lean proofs. The numerical diagnostics distinguish the published matrix witness from two stress operators that meet the norm envelope but are not asserted to lie in the published matrix boxes. They are not industrial benchmarks or evidence of deployment safety. Do not run Python with `-O` or `PYTHONOPTIMIZE`; the script rejects disabled assertions.

### Verification of this distribution

These results were observed in a clean local verification run; they are not GitHub status badges or forecasts.

| Check | Observed result |
|---|---|
| Dependency resolution | Fixed revision retained; manifest unchanged. |
| `lake build --wfail` | Passed; 13 build targets. |
| Source audit | 11 project/dependency Lean files checked. |
| Selected declaration reports | 33 central declaration audits checked. |
| Complete imported-declaration audit | 2,562 kernel-safe declarations checked; only the three allowed standard axioms. |
| Runtime-only compiler helpers | 2,430 excluded from the kernel-proof audit and counted separately. |
| Numerical finite diagnostics | 337,032 trajectory nodes checked across the declared witness/stress cases. |
| General finite-realizer diagnostics | 5,832 machines and 157,464 report maps checked. |
| Generic support diagnostics | 32,768 evidence evaluations checked. |
| Concrete control diagnostics | 16 states, 12 events, 192 transitions, and 256 state pairs checked. |
| Lifecycle diagnostics | 11,491 accepted cases, 806 rejected cases, and 11,488 stale-packet rejections under the declared tests. |

The checked main Lean source has SHA-256 `2355bf93422a5f92a66f901998d3d04301932cec18132f011bd026f96568b5da`. Editing it requires rerunning the checks; this record does not certify a changed source file.

## 3. Exact finite realization

Let `S` be reference states, `A` events, `Q` required answers, and `O` reports. `Semantics S A Q` gives a deterministic transition `step` and current `output`. The response profile of a state is

\[
P_s(w)=\operatorname{output}(\operatorname{run}(s,w)),\qquad w\in A^*.
\]

`FutureEq` equates states with identical profiles for **every finite event sequence**, including the empty sequence. Events whose execution is rejected must have specified behavior; a relevant rejection result belongs in the output semantics.

| Condition or object | Exact role |
|---|---|
| `FiniteIndex` | Finitely many reference representatives cover all response profiles. |
| `Separates` | One admissible report cannot represent states with different future profiles. Reports may be relational and nondeterministic. |
| `TotalReports` | Every admitted state has at least one admissible report. |
| `Realizer` | Finite encoding, exact output and event update, exact report decoding, and rejection of reports compatible with no state. |

`finite_realizer_iff` proves existence of a `Realizer` exactly when `FiniteIndex` and `Separates` hold. `observable_finite_realizer_iff` includes report totality. The definitions of these conditions use the reference behavior and observations, rather than a predicate constructed merely to label this project a mathematical system.

The general construction `realize` uses classical selection of profile representatives. It is an existence theorem, not a general efficient synthesis algorithm. In contrast, `Lifecycle.controlRealizer` supplies an **executable 16-state implementation**, with explicit Boolean encoding and decoding, for the numerical/evidence/obligation instance described below.

### Information limits

`separated_family_injects` proves that any family of distinct profiles must inject into the implementation codes. `current_answer_insufficient` gives states with the same current answer but different answers after evidence withdrawal. `origin_blind_impossible` shows that omitting an origin which can affect an allowed future question prevents exact decoding.

`archiveQuery_infinite_index` and `archive_no_finite_realizer` give an infinite-index example even though each individual answer is Boolean: arbitrarily many distinct archive keys can be queried later. Conversely, `nuisance_irrelevant` and `finite_nuisance_realization` show that an unbounded counter may be omitted when it affects no specified future answer.

These results make the complexity boundary precise. Finite answers do not imply finite memory; finite relevant behavior does. They do not provide a universal polynomial-time algorithm, a fixed archive-size bound, or a unique minimal axiom system.

## 4. From Beacon bounds to finite observation conditions

The numerical development imports the pinned upstream matrix-box certificates. Write

\[
D=38\,307\,648\,433\,896,\qquad
C=6\,304\,775\,962\,688,\qquad
\rho=C/D\approx0.1645826935.
\]

`beacon_rows` obtains the certified row bound. In the two-coordinate integer-grid model, assume a positive integer scale `d`, zero initial difference, the stated matrix boxes, inputs \(c_t\in\{0,1,2\}\), and the actual recurrence

\[
D x_{t+1}=(D I-M)x_t+D d\,c_t e_0.
\]

For every admitted finite horizon, the inequalities \(3C+2D\le3D\) and \(6C<D\) establish an invariant \(\|x_t\|_\infty\le3d\) and then the strict residual bound

\[
\|x_{t+1}-d c_t e_0\|_\infty<d/2.
\]

The desired verdict is **derived from these premises**, rather than assumed. The two exact window theorems give:

| Guarantee | Necessary and sufficient latest-input condition | Lean theorem |
|---|---|---|
| \(\|x_{t+1}\|_\infty\le3d/2\) | \(c_t\le1\) | `beacon_cyber_window_exact` |
| \(\|x_{t+1}\|_\infty\le d/2\) | \(c_t=0\) | `beacon_cyber_zero_window_exact` |

Thus the same certified residual supports different observation requirements for different guarantee thresholds. A sufficient window is relative to the property, model, and margins. It is not an assertion that all historical evidence, all later questions, or all cyber-assurance problems can use a one-step window.

`Lifecycle.cyber_zero_bridge` exposes the stricter rule at the world-model level. `rule_change_requires_recheck` gives a concrete trajectory which passes the broader bound and violates the stricter one, while unchanged evidence changes from `pass` to `hold`. `old_rule_packet_rejected` verifies rejection of the earlier packet under the newly bound rule and generation.

`beacon_window_bound` additionally provides the upstream paired-trajectory bound over an arbitrary finite suffix, under its stated common-matrix and discrepancy assumptions. `scaled_margin_pass` transfers a certified residual and margin to a sound threshold conclusion. These establish a concrete route from residual bounds to guarantees; they do not solve finite-window synthesis for every possible mathematical specification.

**Numerical proof boundary.** This package verifies the discrete integer-grid theorems from the declared, pinned matrix boxes. It does not formalize the continuous convolution, kernel integration, positivity analysis, or derivation of those boxes from physical measurements. It should not be cited as a blanket verification of external analytic Beacon papers. Actual applicability requires establishing the numerical premises for the system being analyzed.

## 5. Evidence withdrawal and finite support generation

For a declared finite world list `worlds`, live evidence `K`, an evidence interpretation `accepts`, and a Boolean property `good`, the compatible worlds satisfy every live evidence item. Entire joint worlds are filtered, preserving their represented correlations.

| Verdict | Good compatible world exists | Bad compatible world exists |
|---|---:|---:|
| `pass` | yes | no |
| `fail` | no | yes |
| `hold` | yes | yes |
| `inconsistent` | no | no |

`pass_iff` requires nonemptiness and the property in all compatible worlds. `evidence_hits_iff` equivalently requires consistency and exclusion of every bad world by some live evidence item. Empty or contradictory evidence models cannot establish a pass by vacuous universal quantification.

`withdrawal_semantics_iff` characterizes preservation of all four verdicts over the declared withdrawal contexts by preservation of both possibility functions. Keeping only today's verdict can lose information needed after withdrawal.

The support construction is also executable:

- `minimalSupports P catalog` enumerates the inclusion-minimal successful supports for a Boolean predicate over subsequences of a finite catalog.
- `finite_support_representation` proves that, for an upward predicate, a retained context succeeds exactly when it contains a member of that support family.
- `minimal_support_antichain` proves that distinct minimal supports do not contain one another.
- `support_semantics_iff` proves equality of the response functions on all catalog subsequences exactly when the minimal support families agree by membership.
- `four_verdicts_from_supports` applies this construction to **exclusion of good worlds** and **exclusion of bad worlds**. Together these two monotone predicates reconstruct all four outcomes, including inconsistency.

The catalog is an **ordered list**, and withdrawal retains subsequences. The formal theorem is not silently an unordered-set theorem for arbitrary list predicates. For the evidence evaluator, conjunction gives the intended interpretation of retained evidence. Inclusion-minimal means no strict sublist still succeeds; it does not mean minimum cardinality, minimum cost, or a unique supporting subset. The entire family is canonical by membership for the fixed predicate and catalog. Support families and exhaustive enumeration can be large. Changing the catalog, property, or world model requires a new analysis.

## 6. Guarantee meaning and responsibility continuity

### Current-context verification and scoped obligations

`Binding` retains origin, subject, action, owner, model, calibration, rule, and generation. `dutyFor` maps this typed binding into the upstream duty representation using a lossless prefix encoding. **`dutyFor_injective` proves that distinct bindings cannot be merged by this adapter.** This is an encoding theorem, not a cryptographic hash or authentication claim.

`issue` produces a packet from the current evidence evaluation. `verify` compares a received packet with a recomputation using the receiver's current context. `stale_rejected` rejects packets carrying a different snapshot. Freshness here depends on changes being represented in the supplied context; the theorem does not discover unreported changes in the world.

`enroll` preserves existing duties and adds a scoped review duty on a non-pass. The concrete numerical equivalence feeds `cyber_bridge`, `beacon_lifecycle`, and `receive_beacon`. They connect the same evaluated claim with nonvacuous numerical assurance and traceable old and newly enrolled obligations.

The upstream lineage requires every existing duty to have an authorized transfer to a nonempty target family or an authorized closure. It handles split and merge paths while retaining sources. The meaning of an authorization is supplied by `Policy`; arbitrary policy predicates are not a proof of legal authority or satisfaction of historical requirements.

`Run` permits arbitrarily many finite checked boundaries, retaining a fixed `origin` in every checked snapshot. Other binding fields and the admitted model/evidence inputs may change. `run_guarantee_responsibility` proves `Run.EveryBoundarySound` throughout the run and preserves a sound endpoint for every initially open duty. At each boundary, a verified pass has nonempty current evidence semantics and the numerical guarantee; a non-pass duty has an endpoint through the complete remaining suffix.

The numerical claim instantiated in `Run` is the broader `cyberClaim` for the selected time. Binding labels alone do not install arbitrary new mathematical rules: another property needs its checked bridge and current evaluation, as illustrated separately by the stricter-rule theorems. `boundary_end_to_end` provides the general interface for a supplied, proved property bridge. Existing obligations remain subject to the policy applied to their sources. A change to the root origin is a new context, rather than an ordinary change inside the same `Run`.

### One executable implementation and its archived lifecycle

The concrete instance retains four Boolean fields: direct evidence, alternative evidence, an unresolved-duty latch, and owner. Its output contains the numerical evidence verdict, latch, and owner. An unbounded nuisance counter is omitted from the 16-state code. `controlRealizer` implements exact encoding, updating, output, and report decoding; `control_realizer_pass_sound` connects its actual output to `cyberClaim`.

This implementation is joined to a concrete archive policy. `controlLineageStep` turns each recorded control transition into an authorized lineage step. `ControlTrace.toHistory` extends the connection to an arbitrary finite trace. `control_drop_requires_close` proves that an existing duty latch can disappear only through an authorized closure by the source owner while the same numerical/evidence rule passes. A restored proof alone does not clear it.

**`beacon_finite_lifecycle_realization` connects one finite realization to all three obligations:** a pass returned by its updated code entails the numerical claim for every currently compatible candidate world; a non-pass leaves a generated obligation with a sound endpoint through the archived suffix; and an already open duty retains its own path through the whole transition and suffix. The numerical and responsibility conclusions refer to the same control transition.

`controlTraceOfEvents` constructs a checked trace from the actual event list. `controlScenarioTrace` exhibits seven events: withdraw both evidence sources, hand off the unresolved duty, restore evidence, attempt an unauthorized closure, attempt closure by the wrong owner, and finally close with the authorized current owner. The proof-recovery step returns a pass while the duty remains open.

This fixture has **one fixed numerical rule, one review scope, and two modeled owners**. The broader `Run` interface does not imply that this 16-state fixture already handles arbitrary rule evolution. Its events advance assurance-review generations while re-evaluating the same three-world, one-step numerical fixture; they do not themselves advance physical trajectory time. Its complete event records, source generations, and lineage remain in an external archive, whose size may grow. Finite online state and finite total historical storage are different claims. Across general `Run` boundaries, the fidelity of the supplied world models to the evolving physical system remains an external modeling obligation.

### Finalization and external premises

`finalizable` requires a current pass, no open duties, and bound records for attribution, authority, approval, authenticity, execution, effect, and resource status. `receive_beacon` connects these gates to the current binding. This finalization condition concerns the **currently evaluated boundary**, not an old pass carried across an arbitrary later history.

`missing_credential_blocks` and `unresolved_duty_blocks` prove that either a missing required credential or an existing unresolved duty blocks finalization, even when a numerical proof is available.

The proof checks the declared relationships among these records. Authenticity, actual authority, the meaning of asserted execution/effect records, a faithful and sufficiently complete world model, and the real system's satisfaction of the numerical premises remain external obligations. Neither a numerical bound nor a `trusted = true` field manufactures such facts. The generic policy must require the appropriate source conditions; the fixed-rule control policy explicitly requires its source owner's authorization and current pass.

## 7. Theorem map and the four research questions

| Research question | Main checked declarations | Scope of the result |
|---|---|---|
| What information is necessary? | `separated_family_injects`, `ambiguous_report_impossible`, `current_answer_insufficient`, `origin_blind_impossible` | Distinguishable future behavior cannot share an exact implementation code/report; explicit omission counterexamples. |
| When can finite guarantees be generated? | `finite_realizer_iff`, both exact Beacon window theorems, `finite_support_representation` | Structural finite-realization criterion, concrete residual-to-window construction, and finite-catalog support generation. |
| What must survive changes and handoff? | `support_semantics_iff`, `dutyFor_injective`, `receive_beacon`, `run_guarantee_responsibility`, `beacon_finite_lifecycle_realization` | Declared evidence semantics, scope identity, every checked boundary, and authorized paths for old/new obligations. |
| When can irrelevant complexity be omitted? | `nuisance_irrelevant`, `controlRealizer`, `archiveQuery_infinite_index`, `archive_no_finite_realizer` | Finite relevant behavior can coexist with unbounded irrelevant state; arbitrary historical queries can prevent finite realization. |

The minimality claims are conditional on the specified semantics and information interface. They do not assert that these named principles form the only possible foundation, or that each field is necessary for every conceivable application. The existence of explicit passing and violating numerical worlds, actual executable realizers, and constructed nonempty traces establishes nonvacuity of the exhibited models relative to Lean's foundations.

## 8. Relationship to existing mathematical theories and potential framework-level novelty

**Review finding.** Within the mathematical theories and assurance frameworks examined in this targeted review, we have not identified another published construction that establishes the full integrated relationship specified in §8.2: quantitative residual bounds, property-dependent finite observation, exact evidence-sensitive judgments under withdrawal, and the generation and authorized continuity of responsibility obligations. This remains a qualified literature-review finding, not a proof of mathematical inequivalence.

The review, updated on 8 December 2026, draws on the cited primary publications, author and institutional records, and the earlier comparative analysis of the four works now included as [15–18]. It deliberately includes theories capable of integrating heterogeneous guarantees, relational verification, quantitative robustness, and semantic analysis of assurance cases, as well as the closely related RISU research series. The depth of review varies by source; this is not a systematic literature search, a proof-by-proof equivalence analysis, or a patent search. Publisher versions and preprints are distinguished below. No independent rerun of the cited alternative systems is claimed here.

### 8.1 Comparison with closely related theories and frameworks

| Existing theory or framework | Established contribution and substantial overlap | Distinction in the construction presented here |
|---|---|---|
| Myhill–Nerode finite realization [1] | Equivalence by future behavior, finite-index characterization, and minimal realization. | The classical realization criterion is specialized to evidence-sensitive future answers and an explicit report interface. The numerical residual-to-observation bridge and responsibility lineage are separate results connected to that realization here. |
| Complete abstract interpretation [2] | Exact preservation of selected semantic properties and constructive completeness conditions for abstract domains. | Exactness here concerns the stated future-event responses, four evidence verdicts, and report decoding. The exhibited abstraction is also connected to a quantitative guarantee and scoped responsibility duties; no general non-reducibility to abstract interpretation is claimed. |
| Assumption-based truth maintenance (ATMS) [3] | Alternative justifications, minimal supporting assumptions, inconsistent environments, and context-dependent derivability. | The finite support construction belongs to this established family of ideas. Here the two support predicates reconstruct all four evidence verdicts, and the resulting non-pass can generate a duty that survives restoration of its numerical proof. |
| Approximately bisimilar symbolic models [4] | Incremental stability enables symbolic approximations of continuous dynamics; bounded state spaces permit finite symbolic models. | For the declared discrete Beacon model, strict residual separation gives exact threshold verdicts, not merely approximate state equivalence. This numerical result is carried into evidence revision and obligation lineage. The wider continuous-system theory of [4] is not replaced by this construction. |
| ModelPlex [5] | Verified synthesis of runtime conformance monitors from hybrid-system proofs, including bounded-deviation reasoning and safe fallback. | Both derive runtime conditions from mathematical guarantees. Here the derived threshold condition is evaluated against revocable evidence, and non-pass judgments generate separately tracked responsibility obligations. The present work does not establish ModelPlex's general hybrid-monitor synthesis guarantees. |
| Contracts for System Design [6] | A generic mathematical theory of contracts, supporting system analysis, refinement, composition, and synthesis. | A claim and its assumptions can be expressed contractually. The additional construction exhibited here links a certified numerical residual to sufficient observation, a withdrawal-sensitive decision, and the authorized disposition of the resulting scoped duty. An encoding in a contract theory is not ruled out. |
| Audit Logic [7] | Formal policy conditions, obligations, decentralized accountability, and auditable justifications. | Responsibility and formal obligations are not new in themselves. Here obligations arise from the same finite evidence judgment that is proved against a quantitative guarantee, and an unresolved duty has a traceable authorized successor or closure. |
| ENTRUST [8] | Design-time and runtime modeling and verification integrated with dynamic assurance cases for self-adaptive systems. | Both integrate verification with changing assurance evidence. Here exact finite realization, the numerical bridge, and the persistence of duties are formulated as connected theorems in one checked development rather than as a claim about the assurance methodology as a whole. |
| CLARISSA / Assurance 2.0 [9] | Theory-based continuous assurance, semantic assessment, defeaters, confidence, and automated assurance-case synthesis. | This is a close integrated assurance approach, not merely a documentation tool. The present construction focuses on exact finite verdict realization from numerical separation and an obligation-lineage invariant: a recovered proof does not by itself discharge an existing duty. |
| Consequence Closure [10] | Determinacy across evidence-compatible realizations, relational witnesses, minimal sufficient semantic distinctions, and preservation of closure, obligations, and routes. | A particularly close semantic comparison. Its published construction derives what must be established at an action boundary. Here certified dynamical residuals derive exact observation conditions, and the finite decision is connected to persistent, source-scoped review duties and their authorized transfer or closure. The relation between the two constructions remains an open comparison question. |
| ACCESS [11] | Model-based assurance-case evaluation at design time and runtime, change-impact analysis, and integration of formal verification artifacts. | Both connect assurance to changes and formal evidence. The present development instead establishes a specific finite realization and numerical-to-evidence-to-lineage theorem chain; it does not claim to replace ACCESS's systems-engineering or assurance-case management scope. |
| Assumption-Based Runtime Verification (ABRV) [12, 23] | Possible executions under assumptions and partial observations determine four verdicts, including inconsistency. Timed monitoring can anticipate verdicts; earlier work also supports changing observation sets and resettable past/future LTL monitors. | Four-valued judgment and partial-observation monitoring are established. The comparison target here is the residual-derived discriminator together with exact replay over a declared catalog of withdrawn evidence and a source-scoped duty history. Reset or refinement of a monitor is not by itself the same as preservation of that history. The present development is not a general MITL or LTL monitor. |
| Reliance Before Closure [13] | Claim-relative qualification of unresolved futures, quantitative stability margins, action-effect bounds, and evidence-bound reliance before overall workflow closure. | A particularly close comparison for the quantitative bridge: neither approach requires all unresolved effects to disappear before a qualified conclusion is possible. Here the residual is derived from the declared Beacon dynamics and used to obtain exact finite observation conditions, with a further checked connection to persistent responsibility obligations. |
| Bounded Agent Closure [14] | Evidence-qualified closure of consequences attributable to an agent, distinguishing revocation from actual operational termination. | Both reject the inference that a favorable control state alone settles responsibility. The scope here is an ongoing finite assurance judgment and the continuity of its duties across review, evidence recovery, and handoff, rather than only agent retirement. The two approaches address overlapping but different closure questions. |
| Hypercontracts [15] | A contract algebra over sets of components accommodates both trace properties and hyperproperties. Composition, refinement, quotient, and weak/strong merging support missing-specification synthesis and integration of perception robustness with physical safety (§§3.3.5–3.4). | Heterogeneous assurance and backward derivation of requirements are not Beacon-specific. The quotient is a residual in an ordered specification algebra, rather than a bound on unobserved dynamical influence. To reproduce this repository's chain, a contract construction would need to connect the quantitative bound to an observation discriminator, revocable evidence semantics, and authorized duty transitions. A faithful hypercontract encoding is not ruled out. |
| Hyperproperty verification by augmented barrier certificates [16] | Multiple executions of discrete-time uncertain dynamical systems are analyzed together; automata-based verification conditions and synthesized barriers establish HyperLTL properties, including opacity and robustness. Shared certificates can establish more than one condition. | Relational and common-certificate assurance already exist, including over continuous state spaces. Here a strict Beacon residual yields an exact threshold discriminator in a narrower integer-grid model, and that discriminator feeds a four-valued evidence judgment and archived duties. A sufficient barrier certificate is not itself an exact observation-realization or evidence-withdrawal theorem. No superiority over general HyperLTL verification is claimed. |
| Quantitative robustness under sensor attacks [17] | Differential dynamic logic, forward/backward safety margins, and simulation distances quantify loss of safety under bounded sensor attacks; certified distances can supply sufficient attack-tolerance budgets. | Quantitative safety margins and backward reasoning about tolerable perturbations are established. Reachable-set distance and a fixed paired-execution difference need not coincide; relational constraints and quantifiers must be matched before transferring results. The present example proves exact latest-input conditions from a discrete residual and connects them to revocable evidence and duties. A robust-control alternative with the same observation and lifecycle semantics remains a serious comparator. |
| Goal-directed ASP for assurance cases [18] | Assurance 2.0 reasoning via s(CASP) checks support, defeaters, logical consistency, adequacy, completeness, and correct or compatible application of reusable theories. | Semantic analysis of assurance cases is not new. The present construction derives a numerical claim and evaluates it over all compatible worlds before enrolling a duty. A logic-program alternative must preserve the required quantification across admissible models and evidence withdrawals; a successful query in a particular stable model is not automatically that universal guarantee. The source-scoped lineage must also be preserved. |
| Guaranteed Safe AI [19] | A general research framework combines a mathematical world model, safety specification, and auditable verifier, explicitly accounting for uncertainty. | This establishes the broader strategy of quantitative, model-relative AI guarantees. The present work offers a particular finite realization and residual/evidence/lineage bridge rather than a general AI safety agenda or a universal verifier. |
| ScenicProver [20] | Compositional probabilistic verification combines contracts, Lean proofs, testing and external assumptions, with assurance-case provenance and targeted testing of unresolved regions. | Integration of heterogeneous evidence and justified omission of testing are established capabilities. The present construction addresses exact future-answer realization under the declared evidence-withdrawal contexts and continuing duties, rather than estimating probabilistic contract satisfaction. A composition with provenance and lifecycle rules remains a plausible alternative. |
| Proof-Carrying Contracts (PC²) [21] | Proof-gated tool operations enforce constraints across modeled outcomes and throughout execution; reusable capability modules and explicit assumptions address the boundary between contractual proof and the world, including allocation of responsibilities. | Enforcement, execution effects, and responsibility allocation are not absent from existing research. The present repository proves a particular numerical observation discriminator and an exact evidence-revision/lineage construction; it does not prove PC²'s general execution-enforcement guarantee. Equivalence through a contract state and proof-obligation encoding is open. |
| Projection Assurance [22] | A further RISU study tests whether distinctions needed for source consequences survive a projected interface and still govern the effect; it separates discrimination, exact realization, operative placement, and coverage. | This is a direct neighboring result for semantic discrimination and realization, not just interface similarity. The specific comparison here is with finite future-event semantics, a certified dynamical residual, evidence withdrawal and authorized persistence of duties. Neither framework is shown to be irreducible to the other. |

The distinctions above describe the constructions identified in the cited sources. They are not negative theorems about the expressive power of those theories. In particular, the related RISU publications [10], [13], [14], and [22] form a substantive neighboring research program; treating any one of them in isolation would understate the overlap. Likewise, [15–18] establish complementary capabilities that must be considered together, not merely compared one by one. References [19–21] retain the other major strands of the earlier comparative analysis; ABRV and ACCESS were already included as [12] and [11].

### Strong combined alternative: what would count as equivalence?

The most demanding comparison is not with an isolated algorithm. A credible alternative could combine hypercontracts for heterogeneous requirements and quotient synthesis [15], relational and quantitative verification [16–17], assurance-case reasoning [18], truth maintenance [3] or ABRV [12, 23], and formal accountability or lineage rules [7, 21]. ScenicProver [20] already demonstrates a substantive combination of contracts, proof, testing and provenance. The RISU series [10, 13, 14, 22] is another integrated alternative to examine. The fact that these works have different primary research questions is not a limitation on their possible combined expressiveness.

For an equivalence test, fix the same admissible worlds and paired executions, the same guarantee queries, the same observation and evidence availability, the same permitted evidence withdrawal and rule changes, and the same authority and duty-disposition policy. An alternative need not use Beacon's name, constants, proof assistant, or implementation. It should derive a sound quantitative-to-observation relation (an equivalent derivation suffices), reproduce the four current and future evidence verdicts including inconsistency, and preserve the identity and authorized continuation or termination of both existing and generated obligations. Exactness of the finite online realization should be tested against those reference answers; the responsibility archive may remain unbounded in either construction. Neither side may assume a desired numerical verdict or an obligation's valid discharge as an input without the corresponding justification.

This comparison would distinguish a genuine difference in the mathematical construction from differences in terminology, modeling convenience, or implementation. It is a proposed equivalence test, not a theorem that the alternatives fail it. Their integration is a viable research direction; this repository has not carried out a full, independent realization and equivalence proof of that combined alternative. Equal-quality cost comparisons are a separate question and are not required for the finite-realization theorem itself.

### 8.2 What constitutes the integrated mathematical contribution?

The comparison is not based on the use of the name *Beacon*, the choice of Lean, or the mere presence of several familiar mathematical techniques. The research question is whether a construction proves the following connected properties under an explicit common semantics, or proves equivalent properties without importing the conclusions as assumptions:

| Mathematical link | Checked evidence in this development |
|---|---|
| **Guarantee requirement → finite observation condition** | `beacon_cyber_window_exact` and `beacon_cyber_zero_window_exact` derive two exact input conditions from the same certified residual and different thresholds (§4). |
| **Observation/evidence → nonvacuous guarantee verdict** | `pass_iff`, `evidence_hits_iff`, and `Lifecycle.cyber_zero_bridge` connect compatible-world semantics to the relevant claim; an empty compatible set cannot certify it (§§4–5). |
| **Evidence withdrawal → preserved decision meaning** | `withdrawal_semantics_iff`, `support_semantics_iff`, and `four_verdicts_from_supports` characterize what suffices to reproduce the declared four verdicts after evidence withdrawal (§5). |
| **Finite realization → guarantee and continuing responsibility** | `Lifecycle.beacon_finite_lifecycle_realization` connects the output of the actual finite code to numerical assurance and the sound endpoints of old and newly enrolled duties through the same transition and its archived suffix (§6). |
| **Successive changes → checked boundaries and scoped continuity** | `Lifecycle.run_guarantee_responsibility`, `Lifecycle.dutyFor_injective`, and `Lifecycle.old_rule_packet_rejected` address boundary re-evaluation, scope identity, and rejection of a stale context, within their respective hypotheses (§§4, 6). |

The key distinction can be seen without relying on a claim of general novelty. With the same declared Beacon dynamics, the threshold $3d/2$ requires distinguishing $c_t \le 1$ from $c_t=2$, whereas the threshold $d/2$ requires distinguishing $c_t=0$ from $c_t\ne 0$. The required distinction is derived from the certified residual, rather than assigned as an independent monitoring rule. This is an exact discriminator for a specified numerical claim; it is not a claim to synthesize an optimal physical sensor placement or to establish the trustworthiness of the input evidence. In the fixed-rule lifecycle fixture, evidence withdrawal changes the decision and can enroll a review duty. Restoring evidence can restore the pass without clearing that duty. Handoff and closure are checked against the archived lineage and its authorization policy. Thus the finite numerical judgment and the continuity of responsibility are connected but not conflated.

The general exact-realization theorem and the support mathematics have classical foundations. The numerical bridge, executable instance, and lifecycle theorems make their connection explicit and testable in a particular mathematical construction. This does not establish a general synthesis algorithm for arbitrary guarantees, a universally finite responsibility archive, or the formal verification of every continuous or physical premise of Beacon.

### 8.3 Originality assessment

**The potential novelty of Beacon × Finite Closure lies at the level of its integrated mathematical framework, not necessarily in the individual mathematical ingredients.** Within the scope of the reviewed publications and research records [1–23], including the constituent studies of the strong combined alternative discussed above, we have not identified a published construction establishing the full relationship described in §8.2: deriving finite observation conditions from quantitative residual bounds, realizing the corresponding evidence-sensitive judgment, preserving its meaning under withdrawal, and linking that judgment to the generation and authorized continuity of responsibility obligations. Nor have we identified a published demonstration of an equivalent construction under the stated neutral comparison conditions.

This supports treating framework-level novelty as a substantive research hypothesis, rather than rejecting it merely because the component mathematics is established. In particular, the ability to combine heterogeneous assurance, verify multiple executions with common certificates, infer missing requirements, reason from safety margins, or maintain assumption-dependent verdicts is not on its own the claimed novelty: each has strong precedents. The framework's inspectable definitions, existence results, executable constructions, bridge theorems, and counterexamples provide a concrete basis on which that hypothesis can be tested by others.

The strongest remaining test is whether a close alternative, including a composition of the theories in [15–18] with established evidence and accountability mechanisms, can preserve the same numerical, evidential, and responsibility semantics under the same declared premises and admissible changes. Such a reduction or equivalence would refine the originality assessment. Conversely, a proved structural separation would strengthen it. Neither has been established by this review. We welcome comparisons, equivalent constructions, and counterexamples.

This is a scoped literature-review finding and an identified research contribution, **not** a claim of world-first status, mathematical inequivalence, patent novelty, or a new axiomatic foundation of mathematics. Lean verification establishes the formal claims under their premises; it does not establish priority, empirical economic superiority, or academic novelty by itself.

### Primary references

1. W. D. Nichols and R. G. Underwood, *Algebraic Myhill–Nerode Theorems* (2011). [DOI: 10.1016/j.tcs.2010.10.016](https://doi.org/10.1016/j.tcs.2010.10.016). Includes the classical finite-index characterization and algebraic generalizations.
2. R. Giacobazzi, F. Ranzato, and F. Scozzari, *Making Abstract Interpretations Complete* (2000). [DOI: 10.1145/333979.333989](https://doi.org/10.1145/333979.333989); [author-hosted text](https://www.sci.unich.it/~scozzari/paper/JACM00.pdf).
3. J. de Kleer, *An assumption-based TMS* (1986). [DOI: 10.1016/0004-3702(86)90080-9](https://doi.org/10.1016/0004-3702%2886%2990080-9); [author-hosted text](https://dekleer.org/Publications/An%20Assumption-Based%20TMS.pdf).
4. G. Pola, A. Girard, and P. Tabuada, *Approximately bisimilar symbolic models for nonlinear control systems* (2008). [DOI: 10.1016/j.automatica.2008.02.021](https://doi.org/10.1016/j.automatica.2008.02.021); [author preprint](https://arxiv.org/abs/0706.0246).
5. S. Mitsch and A. Platzer, *ModelPlex: verified runtime validation of verified cyber-physical system models* (2016). [DOI and open-access article](https://doi.org/10.1007/s10703-016-0241-z).
6. A. Benveniste et al., *Contracts for System Design* (2018). [DOI: 10.1561/1000000053](https://doi.org/10.1561/1000000053); [author-institution record](https://research-explorer.ista.ac.at/record/5677).
7. J. G. Cederquist et al., *An Audit Logic for Accountability* (2005). [Author preprint](https://arxiv.org/abs/cs/0502091); [DOI: 10.1109/POLICY.2005.5](https://doi.org/10.1109/POLICY.2005.5).
8. R. Calinescu et al., *Engineering Trustworthy Self-Adaptive Software with Dynamic Assurance Cases*. [Journal article DOI: 10.1109/TSE.2017.2738640](https://doi.org/10.1109/TSE.2017.2738640); [authors' ENTRUST project](https://www-users.york.ac.uk/~sg778/ENTRUST/); [repository text](https://eprints.whiterose.ac.uk/120173/8/TSE2738640.pdf).
9. S. Varadarajan et al., *Enabling Theory-based Continuous Assurance: A Coherent Approach with Semantics and Automated Synthesis* (2024). [DOI: 10.1007/978-3-031-68738-9_13](https://doi.org/10.1007/978-3-031-68738-9_13); [author-hosted text](https://www.csl.sri.com/~rushby/papers/sassur24.pdf).
10. M. Lee, *Consequence Closure: Semantic Assurance at the Machine Action Boundary*, RISU Technical Note 2026-03 (25 August 2026). [Institutional record](https://risuinstitute.org/research/technical-notes/2026-03/); [DOI: 10.5281/zenodo.22095709](https://doi.org/10.5281/zenodo.22095709); [full technical note](https://risuinstitute.org/research/technical-notes/2026-03/RISU_Technical_Note_2026-03_Consequence_Closure.pdf). Technical publication status is not a claim of independent peer review.
11. R. Wei et al., *ACCESS: Assurance Case Centric Engineering of Safety-critical Systems* (2024). [DOI: 10.1016/j.jss.2024.112034](https://doi.org/10.1016/j.jss.2024.112034); [University of York record](https://eprints.whiterose.ac.uk/id/eprint/211554/).
12. A. Cimatti, T. M. Grosen, K. G. Larsen, S. Tonetta, and M. Zimmermann, *Exploiting Assumptions for Effective Monitoring of Real-Time Properties under Partial Observability*. Software and Systems Modeling (2026), version of record published 14 July 2026. [Publisher article](https://link.springer.com/article/10.1007/s10270-026-01394-6); [DOI: 10.1007/s10270-026-01394-6](https://doi.org/10.1007/s10270-026-01394-6); [arXiv:2409.05456](https://arxiv.org/abs/2409.05456). See §3 for four-valued semantics and §4 for the monitoring algorithm.
13. M. Lee, *Reliance Before Closure: Evidence-Qualified Stability for Machine Decisions Under Unresolved Effects*, RISU Technical Note 2026-02 (21 August 2026). [Institutional record](https://risuinstitute.org/research/technical-notes/2026-02/); [DOI: 10.5281/zenodo.22038494](https://doi.org/10.5281/zenodo.22038494); [research overview](https://risuinstitute.org/work/reliance-before-closure/).
14. M. Lee, *From Revocation to Closure: Verifying Attributable Consequences in AI Agent Decommissioning*, RISU Technical Note 2026-01 (18 August 2026). [Institutional publication index](https://risuinstitute.org/research/); [DOI: 10.5281/zenodo.22005109](https://doi.org/10.5281/zenodo.22005109); [reference implementation](https://github.com/risu-research/bounded-agent-closure). The comparison here uses the institutional overview and published implementation scope.
15. I. Incer, A. Benveniste, A. Sangiovanni-Vincentelli, and S. A. Seshia, *Hypercontracts*. Formal Methods in System Design **66**, 455–497 (2025). [Publisher article and DOI: 10.1007/s10703-025-00473-6](https://doi.org/10.1007/s10703-025-00473-6). See §§3.3.5–3.4, Proposition 3.1, and §5.3.4. The [publisher correction](https://doi.org/10.1007/s10703-025-00485-2) concerns Fig. 1(a).
16. M. Anand, V. Murali, A. Trivedi, and M. Zamani, *Verification of Hyperproperties for Dynamical Systems via Barrier Certificates*. IEEE Transactions on Automatic Control **69**(10), 6920–6934 (2024). [DOI: 10.1109/TAC.2024.3384448](https://doi.org/10.1109/TAC.2024.3384448); [institutional record](https://experts.colorado.edu/display/pubid_376096); [author preprint arXiv:2105.05493v2](https://arxiv.org/abs/2105.05493v2), which includes “Uncertain” in its title. The earlier comparative analysis uses §§3–4 of v2 (including Lemmas 3.8–3.9 and Theorem 3.10), not journal-version theorem numbering.
17. J. Xiang, R. Lanotte, S. Tini, S. Chong, and M. Merro, *Measuring Robustness in Cyber-Physical Systems under Sensor Attacks*. Nonlinear Analysis: Hybrid Systems **56**, 101559 (2025). [DOI: 10.1016/j.nahs.2024.101559](https://doi.org/10.1016/j.nahs.2024.101559); [author record](https://people.seas.harvard.edu/~chong/abstracts/XiangLCSM2025.html); [author preprint arXiv:2403.05829v1](https://arxiv.org/abs/2403.05829v1). The earlier analysis uses v1, in particular Definitions 8–9, Theorems 3–6, and §§6.3–6.4.
18. A. Murugesan, I. Wong, J. Arias, R. Stroud, S. Varadarajan, E. Salazar, G. Gupta, R. Bloomfield, and J. Rushby, *Automating Semantic Analysis of System Assurance Cases Using Goal-Directed ASP*. Theory and Practice of Logic Programming **24**(4), 805–824 (issue dated July 2024; published online 15 January 2025). [Publisher article and DOI: 10.1017/S1471068424000425](https://doi.org/10.1017/S1471068424000425); [author preprint arXiv:2408.11699v5](https://arxiv.org/abs/2408.11699v5). The earlier analysis uses §§3 and 5 of v5.
19. D. “davidad” Dalrymple et al., *Towards Guaranteed Safe AI: A Framework for Ensuring Robust and Reliable AI Systems* (2024), position paper. [arXiv:2405.06624v3](https://arxiv.org/abs/2405.06624v3); [full HTML](https://arxiv.org/html/2405.06624v3). See §3 and Appendix B.
20. E. Vin, L. Horowitz, K. A. Miller, I. Incer, S. A. Seshia, and D. J. Fremont, *ScenicProver: A Framework for Compositional Probabilistic Verification of Learning-Enabled Systems* (preprint, first posted in 2025; revised in 2026). [arXiv:2511.02164](https://arxiv.org/abs/2511.02164); [author publication record](https://people.eecs.berkeley.edu/~sseshia/pubs/b2hd-vin-arxiv25.html). This reference uses the revised author list and reported scope; no conference acceptance or independent reproduction is claimed.
21. C. Ciliberto, A. Rudi, and E. Tassi, *Proof-Carrying Contracts: Commitments AI Agents Cannot Break* (preprint, 20 October 2026). [arXiv:2610.28484](https://arxiv.org/abs/2610.28484); [author research page](https://www.di.ens.fr/~rudi/programs/pc2.html). The earlier comparative analysis considers the first version's §§4–5, Theorem 5 and §6.5; this is not an assertion that its full mechanization was independently built.
22. M. Lee, *Projection Assurance: Consequence-Relevant Semantics Across Agent-Facing Interfaces*, RISU Technical Note 2026-04 (28 August 2026). [Institutional record](https://risuinstitute.org/research/technical-notes/2026-04/); [DOI: 10.5281/zenodo.22149639](https://doi.org/10.5281/zenodo.22149639); [research overview](https://risuinstitute.org/work/projection-assurance/). This comparison uses the published institutional description of the formal and bounded implementation scope, not an independently checked equivalence proof.
23. A. Cimatti, C. Tian, and S. Tonetta, *Assumption-Based Runtime Verification with Partial Observability and Resets*. Runtime Verification (RV 2019), LNCS **11757**, 165–184 (2019). [Publisher chapter and DOI: 10.1007/978-3-030-32079-9_10](https://doi.org/10.1007/978-3-030-32079-9_10). An earlier result on dynamic observables and resettable monitoring; it is not cited as a theorem about arbitrary evidence-withdrawal archives or responsibility lineage.


## 9. Minimal repository layout

The repository contains eight files. Verification output is generated on demand.

| File | Purpose |
|---|---|
| `BeaconFiniteClosure.lean` | Definitions, general theorems, concrete realizations, and counterexamples. |
| `README.md` | Mathematical specification, proof boundaries, comparison, and reproduction instructions. |
| `lean-toolchain` | Exact Lean version. |
| `lakefile.toml` | Library target and fixed dependency revision. |
| `lake-manifest.json` | Resolved dependency lock generated by Lake. |
| `verify.py` | Source/pin audit, transitive-axiom audit, and independent exact diagnostics. |
| `.github/workflows/verify.yml` | Reproducible checks on push, pull request, and manual dispatch. |
| `.gitignore` | Excludes local build products and transient outputs. |

## 日本語での位置づけ

**Beacon×有限閉包は、有限保証の生成と責任義務の継続を扱う、Leanで形式化された数理的枠組みとして提示する。** 「数理体系であるための普遍的な必要十分条件」を自己定義して証明する構成にはしていない。独立に定義した意味論について有限実現の必要十分条件を証明し、実行可能な16状態の実現、具体的なBeacon数理証拠、証拠失効時の再判定、責任義務の承継を接続している。

根本原点は一つの文脈内で固定する。規則や証拠が変われば現在の条件で再評価し、証明が回復しても既存の義務を自動的に消さない。有限化するのは指定された将来の問いに答える判定状態であり、責任・証拠の全履歴が有限サイズになるという主張ではない。

### 既存の数理体系との関係と独自性

Myhill–Nerode理論、完全抽象解釈、ATMS、有限記号モデル理論、ModelPlex、契約理論、監査論理など、個々の数学的要素には重要な先行研究がある。さらに、ENTRUST、CLARISSA、ACCESS、部分観測下の仮定ベース実行時検証（ABRV）、Consequence Closure、Reliance Before Closure、Bounded Agent Closure、Projection Assuranceを比較対象とした（§8、文献[1–14, 22–23]）。特にRISUの関連四研究は一つの近接研究群として評価し、部分観測と四値判定、意味上必要な識別、残余影響と証拠に基づく判断などの重複を認める。

異種保証の統合と必要仕様の逆算を扱うHypercontracts [15]、複数実行に対する共通のバリア証明を扱う研究 [16]、安全余裕とセンサー攻撃耐性を定量的に結ぶ研究 [17]、Goal-directed ASPによる保証論証の意味検査 [18] も含めて比較した。Guaranteed Safe AI、ScenicProver、Proof-Carrying Contracts [19–21] も考慮している。したがって、異種保証の統合、関係的保証、必要条件の逆算、証拠に基づく部分観測下の判定、保証論証の意味検査そのものを本体系だけの成果とは位置づけない。

**今回調査した既存の数理体系・保証フレームワーク（文献[1–23]）の範囲では、保証目的に応じた有限観測条件を定量的な残余拘束から導出し、その判断を有限実現・証拠失効時の意味保存・責任義務の生成と正当な承継／終了まで一貫して接続する数理構成、または同じ意味を保存することが示された等価構成は、他に確認できていない。**

本研究の具体的な独自性候補は、既知の定理を使用していることや複数の機能を備えていること自体ではなく、それらを同一の保証判断と責任義務へ結び付ける数理的な構成にある。実際に宣言された数値モデルにおいて同じ残余拘束から異なる保証閾値に応じた必要十分な入力条件を導出し、有限の実装による判定を、現在の数値保証と既存・新規の責任義務の保存へ接続している。物理的な残余影響の縮小や保証の回復が、過去に発生した責任義務の消失を意味しないことも明示した。

最も厳しい比較は、Hypercontracts、関係的・定量的検証、保証論証、証拠管理、責任管理を強く組み合わせた代替方式や、近接研究群との比較である。同じ世界・観測・証拠失効・規則変更・責任方針を与え、同じ判定と責任の継続を再現できるかを評価する。別の数学・証明方式による等価構成も比較対象とする。この統合代替方式の独立構築と等価性の証明は未実施であり、各先行研究の目的が異なることをもって非等価性を主張するものではない。

したがって、個々の数学的要素が既知であっても、統合的な数理体系そのものに新規性が存在する可能性はある。これは限定的な文献調査に基づく研究上の評価であり、網羅的調査、既存体系との数学的非等価性、世界初、特許上の新規性、経済的優位性を立証したという意味ではない。既存体系による等価構成や反例を含む第三者の検証を歓迎する。

---

Copyright © 2026 AI Assurance, Inc. All rights reserved.

No patent license is granted by this publication.

