import ResponsibilityOS.ObservationClosure
import ResponsibilityOS.CrossAssurance
import ResponsibilityOS.ObligationLineage
import ResponsibilityOS.EvidenceDecoding

/-!
# Beacon × Finite Closure: a mathematical foundation for lifecycle assurance
Kernel-checked formalization with an executable finite instance.
Recheck the complete file with the pinned toolchain after every change.
The semantic characterization is intentionally independent of proprietary names.
The concrete bridge uses the upstream Beacon matrix theorem, not a postulated bound.
-/

namespace BeaconFiniteClosure

/-! ## 1. Independent observable semantics and exact finite realizability -/

structure Semantics (S A Q : Type) where
  step : S → A → S
  output : S → Q

def run {S A Q : Type} (m : Semantics S A Q) (s : S) : List A → S
  | [] => s
  | a :: rest => run m (m.step s a) rest

def profile {S A Q : Type} (m : Semantics S A Q) (s : S) : List A → Q :=
  fun w => m.output (run m s w)

def FutureEq {S A Q : Type} (m : Semantics S A Q) (s t : S) : Prop :=
  profile m s = profile m t

theorem future_output {S A Q : Type} {m : Semantics S A Q} {s t : S}
    (h : FutureEq m s t) : m.output s = m.output t :=
  congrFun h []

theorem future_step {S A Q : Type} {m : Semantics S A Q} {s t : S}
    (h : FutureEq m s t) (a : A) : FutureEq m (m.step s a) (m.step t a) := by
  funext w
  exact congrFun h (a :: w)

/-- No single report may represent histories that require different future answers.
    Reports can be nondeterministic and correlated; impossible reports are allowed. -/
def Separates {S A Q O : Type} (m : Semantics S A Q) (report : S → O → Prop) : Prop :=
  ∀ s t o, report s o → report t o → FutureEq m s t

/-- Finitely many distinct response profiles, expressed without a finite-state machine. -/
def FiniteIndex {S A Q : Type} (m : Semantics S A Q) : Prop :=
  ∃ n : Nat, ∃ representative : Fin n → S,
    ∀ s, ∃ i, FutureEq m (representative i) s

/-- An implementation must give the correct current answer, exact update and
    exact decoding from reports. An impossible report must not be accepted. -/
structure Realizer {S A Q O : Type} (m : Semantics S A Q) (report : S → O → Prop)
    (n : Nat) where
  encode : S → Fin n
  update : Fin n → A → Fin n
  output : Fin n → Q
  decode : O → Option (Fin n)
  output_ok : ∀ s, output (encode s) = m.output s
  update_ok : ∀ s a, update (encode s) a = encode (m.step s a)
  decode_ok : ∀ s o, report s o → decode o = some (encode s)
  empty_ok : ∀ o, (¬ ∃ s, report s o) → decode o = none

theorem equal_code_future {S A Q O : Type} {m : Semantics S A Q}
    {report : S → O → Prop} {n : Nat} (r : Realizer m report n) {s t : S}
    (h : r.encode s = r.encode t) : FutureEq m s t := by
  funext w
  induction w generalizing s t with
  | nil => exact (r.output_ok s).symm.trans ((congrArg r.output h).trans (r.output_ok t))
  | cons a w ih =>
    apply ih
    rw [← r.update_ok s a, ← r.update_ok t a, h]

/-- Construct an exact finite realization from finite behavioral index and report
    separation; classical existence is not an executable synthesis algorithm. -/
noncomputable def realize {S A Q O : Type} (m : Semantics S A Q)
    (report : S → O → Prop) (s0 : S) (n : Nat) (rep : Fin n → S)
    (cover : ∀ s, ∃ i, FutureEq m (rep i) s) (sep : Separates m report) :
    Realizer m report n := by
  classical
  let defaultIndex : Fin n := Classical.choose (cover s0)
  let pick : (List A → Q) → Fin n := fun f =>
    if h : ∃ i, profile m (rep i) = f then Classical.choose h else defaultIndex
  let enc : S → Fin n := fun s => pick (profile m s)
  have rep_ok (s : S) : FutureEq m (rep (enc s)) s := by
    have h : ∃ i, profile m (rep i) = profile m s := cover s
    change profile m (rep (pick (profile m s))) = profile m s
    dsimp [pick]
    rw [dif_pos h]
    exact Classical.choose_spec h
  have enc_same {s t : S} (h : FutureEq m s t) : enc s = enc t :=
    congrArg pick h
  let dec : O → Option (Fin n) := fun o =>
    if h : ∃ s, report s o then some (enc (Classical.choose h)) else none
  refine ⟨enc, (fun i a => enc (m.step (rep i) a)),
    (fun i => m.output (rep i)), dec, ?_, ?_, ?_, ?_⟩
  · intro s; exact future_output (rep_ok s)
  · intro s a; exact enc_same (future_step (rep_ok s) a)
  · intro s o hs
    have h : ∃ t, report t o := ⟨s, hs⟩
    change (if h' : ∃ t, report t o then some (enc (Classical.choose h')) else none) = some (enc s)
    rw [dif_pos h]
    exact congrArg some (enc_same (sep (Classical.choose h) s o (Classical.choose_spec h) hs))
  · intro o h
    simp [dec, h]

/-- Necessary and sufficient conditions for exact finite operational semantics.
    This is a classification within this specified class, not a definition of all mathematics. -/
theorem finite_realizer_iff {S A Q O : Type} (m : Semantics S A Q)
    (report : S → O → Prop) (s0 : S) :
    (∃ n, Nonempty (Realizer m report n)) ↔ FiniteIndex m ∧ Separates m report := by
  classical
  constructor
  · rintro ⟨n, ⟨r⟩⟩
    let rep : Fin n → S := fun i =>
      if h : ∃ s, r.encode s = i then Classical.choose h else s0
    constructor
    · refine ⟨n, rep, ?_⟩
      intro s
      refine ⟨r.encode s, equal_code_future r ?_⟩
      have h : ∃ t, r.encode t = r.encode s := ⟨s, rfl⟩
      change r.encode (if h' : ∃ t, r.encode t = r.encode s then Classical.choose h' else s0) = r.encode s
      rw [dif_pos h]
      exact Classical.choose_spec h
    · intro s t o hs ht
      apply equal_code_future r
      exact Option.some.inj ((r.decode_ok s o hs).symm.trans (r.decode_ok t o ht))
  · rintro ⟨⟨n, rep, cover⟩, sep⟩
    exact ⟨n, ⟨realize m report s0 n rep cover sep⟩⟩

/-- A usable observation interface provides at least one report for every
    admitted state. This is separate from separation and finite index. -/
def TotalReports {S O : Type} (report : S → O → Prop) : Prop :=
  ∀ s, ∃ o, report s o

theorem observable_finite_realizer_iff {S A Q O : Type} (m : Semantics S A Q)
    (report : S → O → Prop) (s0 : S) :
    ((∃ n, Nonempty (Realizer m report n)) ∧ TotalReports report) ↔
      FiniteIndex m ∧ Separates m report ∧ TotalReports report := by
  constructor
  · rintro ⟨h, total⟩
    obtain ⟨finite, sep⟩ := (finite_realizer_iff m report s0).mp h
    exact ⟨finite, sep, total⟩
  · rintro ⟨finite, sep, total⟩
    exact ⟨(finite_realizer_iff m report s0).mpr ⟨finite, sep⟩, total⟩

/-- Every implementation must distinguish any family of pairwise different profiles.
    In particular an m-element separated family injects into the n codes. -/
theorem separated_family_injects {S A Q O I : Type} {m : Semantics S A Q}
    {report : S → O → Prop} {n : Nat} (r : Realizer m report n) (f : I → S)
    (separate : ∀ i j, FutureEq m (f i) (f j) → i = j) :
    ∀ i j, r.encode (f i) = r.encode (f j) → i = j := by
  intro i j h
  exact separate i j (equal_code_future r h)

/-- A single ambiguous report is an impossibility witness. -/
theorem ambiguous_report_impossible {S A Q O : Type} {m : Semantics S A Q}
    {report : S → O → Prop} (s t : S) (o : O) (hs : report s o) (ht : report t o)
    (different : ¬ FutureEq m s t) : ¬ ∃ n, Nonempty (Realizer m report n) := by
  intro h
  exact different (((finite_realizer_iff m report s).mp h).2 s t o hs ht)

/-! ## 2. Actual Beacon-generated window and its decision separation -/

open ResponsibilityOS.ObservationClosure

abbrev D : Int := ResponsibilityOS.CrossAssurance.Concrete.D
abbrev C : Int := ResponsibilityOS.CrossAssurance.Concrete.C

theorem beacon_rows (M : Nat → Nat → Int)
    (boxes : ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, inBox 1 M i j) :
    ∀ i ∈ List.range 2, mass (List.range 2) (op D M i) ≤ C := by
  intro i hi
  have h := beacon_contraction (List.mem_range.mp hi) 1 0 (by decide) M (boxes i hi)
  change mass (List.range 2) (op ResponsibilityOS.CrossAssurance.Concrete.D M i) ≤ C
  rw [← ResponsibilityOS.CrossAssurance.Concrete.denominator_value]
  simpa [C, ResponsibilityOS.CrossAssurance.Concrete.C] using h.1

/-- The paired-trajectory bound is evaluated on a suffix. Both trajectories must
    share the stated matrix; the discrepancy inputs and initial radius are primitive. -/
theorem beacon_window_bound (N n : Nat) (M : Nat → Nat → Int)
    (x z u v : Nat → Nat → Int) (E : Int) (ζ : Nat → Int)
    (boxes : ∀ i ∈ List.range N, ∀ j ∈ List.range N, inBox 1 M i j)
    (initial : ∀ i ∈ List.range N, mag (x 0 i-z 0 i) ≤ E)
    (input : ∀ t, t < n → ∀ i ∈ List.range N, mag (u t i-v t i) ≤ ζ t)
    (leftStep : ∀ t, t < n → ∀ i ∈ List.range N,
      D*x (t+1) i = dot (List.range N) (op D M i) (x t) + D*u t i)
    (rightStep : ∀ t, t < n → ∀ i ∈ List.range N,
      D*z (t+1) i = dot (List.range N) (op D M i) (z t) + D*v t i) :
    ∀ i ∈ List.range N, D^n*mag (x n i-z n i) ≤ pairedNumerator D C E ζ n := by
  have left' : ∀ t, t < n → ∀ i ∈ List.range N,
      diag 1*x (t+1) i = dot (List.range N) (op (diag 1) M i) (x t) + diag 1*u t i := by
    simpa only [ResponsibilityOS.CrossAssurance.Concrete.denominator_value] using leftStep
  have right' : ∀ t, t < n → ∀ i ∈ List.range N,
      diag 1*z (t+1) i = dot (List.range N) (op (diag 1) M i) (z t) + diag 1*v t i := by
    simpa only [ResponsibilityOS.CrossAssurance.Concrete.denominator_value] using rightStep
  simpa only [ResponsibilityOS.CrossAssurance.Concrete.denominator_value, Int.mul_one] using
    beacon_paired_bound N 1 n (by decide) M x z u v E ζ boxes initial input left' right'

/-- Scaled margin rule; the error bound is not assumed to be exact. -/
theorem scaled_margin_pass (D' : Int) (n : Nat) (a b R limit : Int)
    (positive : 0 < D') (residual : D'^n * mag (a-b) ≤ R)
    (margin : D'^n * mag b + R ≤ D'^n * limit) : mag a ≤ limit := by
  have triangle : mag a ≤ mag (a-b) + mag b := by
    calc
      mag a = mag (a-b+b) := congrArg mag (by omega)
      _ ≤ _ := mag_triangle _ _
  have h : D'^n * mag a ≤ D'^n * (mag (a-b) + mag b) :=
    Int.mul_le_mul_of_nonneg_left triangle (Int.pow_nonneg (Int.le_of_lt positive))
  rw [Int.mul_add] at h
  have pos : 0 < D'^n := Int.pow_pos positive
  exact Int.le_of_mul_le_mul_left (Int.le_trans h (by omega)) pos

def impulse (d : Int) (c : Nat → Int) (t i : Nat) : Int :=
  if i = 0 then c t*d else 0

/-- A fixed one-step window is exact for the current intervention question in
    this declared two-coordinate model. The actual difference obeys the linear
    difference equation; it is not assumed to satisfy the desired threshold.
    3*C/D < 1/2 is the separation budget. -/
theorem beacon_cyber_tail (M : Nat → Nat → Int) (x : Nat → Nat → Int)
    (c : Nat → Int) (d : Int) (n : Nat) (hd : 0 < d)
    (boxes : ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, inBox 1 M i j)
    (initial : ∀ i ∈ List.range 2, x 0 i = 0)
    (bits : ∀ t, t < n → 0 ≤ c t ∧ c t ≤ 2)
    (step : ∀ t, t < n → ∀ i ∈ List.range 2,
      D*x (t+1) i = dot (List.range 2) (op D M i) (x t) + D*impulse d c t i)
    (t : Nat) (ht : t < n) :
    ∀ i ∈ List.range 2, 2*mag (x (t+1) i - impulse d c t i) < d := by
  have rows := beacon_rows M boxes
  have hdD : 0 < D := by decide
  have impulseMag (k : Nat) (hk : k < n) (i : Nat) : mag (impulse d c k i) ≤ 2*d := by
    by_cases hi : i = 0
    · rw [impulse, if_pos hi, mag_product, mag_nonnegative_eq (bits k hk).1,
        mag_nonnegative_eq (Int.le_of_lt hd)]
      exact Int.mul_le_mul_of_nonneg_right (bits k hk).2 (Int.le_of_lt hd)
    · simp [impulse, hi, mag]; omega
  have budget : C*(3*d) + D*(2*d) ≤ D*(3*d) := by
    change (6304775962688 : Int)*(3*d) + 38307648433896*(2*d) ≤ 38307648433896*(3*d)
    omega
  have inv : ∀ i ∈ List.range 2, mag (x t i) ≤ 3*d :=
    state_invariant (List.range 2) (op D M) x (impulse d c) D C (3*d) (2*d) t hdD (by omega)
      rows (fun i hi => by rw [initial i hi]; simp [mag]; omega)
      (fun k hk i _ => impulseMag k (by omega) i) budget
      (fun k hk i hi => step k (by omega) i hi)
  have tail (i : Nat) (hi : i ∈ List.range 2) :
      2*mag (x (t+1) i - impulse d c t i) < d := by
    have eq : D*(x (t+1) i-impulse d c t i) = dot (List.range 2) (op D M i) (x t) := by
      rw [Int.mul_sub, step t ht i hi]; omega
    have h := Int.le_trans (bounded_dot (List.range 2) (op D M i) (x t) (3*d) inv)
      (Int.mul_le_mul_of_nonneg_right (rows i hi) (by omega : 0 ≤ 3*d))
    rw [← eq, mag_product, mag_nonnegative_eq (Int.le_of_lt hdD)] at h
    change (38307648433896 : Int)*mag (x (t+1) i-impulse d c t i) ≤ 6304775962688*(3*d) at h
    omega
  exact tail

theorem beacon_cyber_window_exact (M : Nat → Nat → Int) (x : Nat → Nat → Int)
    (c : Nat → Int) (d : Int) (n : Nat) (hd : 0 < d)
    (boxes : ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, inBox 1 M i j)
    (initial : ∀ i ∈ List.range 2, x 0 i = 0)
    (bits : ∀ t, t < n → 0 ≤ c t ∧ c t ≤ 2)
    (step : ∀ t, t < n → ∀ i ∈ List.range 2,
      D*x (t+1) i = dot (List.range 2) (op D M i) (x t) + D*impulse d c t i)
    (t : Nat) (ht : t < n) :
    (∀ i ∈ List.range 2, 2*mag (x (t+1) i) ≤ 3*d) ↔ c t ≤ 1 := by
  have tail := beacon_cyber_tail M x c d n hd boxes initial bits step t ht
  constructor
  · intro good
    by_cases hle : c t ≤ 1
    · exact hle
    · exfalso
      have hc : c t = 2 := by have hb := bits t ht; omega
      have hi : 0 ∈ List.range 2 := by decide
      have hu : impulse d c t 0 = 2*d := by simp [impulse, hc]
      have lower := mag_difference (x (t+1) 0) (x (t+1) 0-impulse d c t 0)
      have eq : x (t+1) 0 - (x (t+1) 0-impulse d c t 0) = impulse d c t 0 := by omega
      rw [eq, hu, mag_nonnegative_eq (by omega : 0 ≤ 2*d)] at lower
      have hg := good 0 hi
      have hr := tail 0 hi
      rw [hu] at hr
      omega
  · intro hc i hi
    have hu : mag (impulse d c t i) ≤ d := by
      by_cases h0 : i = 0
      · rw [impulse, if_pos h0, mag_product, mag_nonnegative_eq (bits t ht).1,
          mag_nonnegative_eq (Int.le_of_lt hd)]
        simpa using Int.mul_le_mul_of_nonneg_right hc (Int.le_of_lt hd)
      · simp [impulse, h0, mag]; omega
    have tri : mag (x (t+1) i) ≤ mag (x (t+1) i-impulse d c t i) + mag (impulse d c t i) := by
      calc
        mag (x (t+1) i) = mag (x (t+1) i-impulse d c t i+impulse d c t i) := congrArg mag (by omega)
        _ ≤ _ := mag_triangle _ _
    have hr := tail i hi
    omega

/-- Tightened threshold: the same numerical residual distinguishes zero
    intervention from every positive intervention. A rule change can change verdict. -/
theorem beacon_cyber_zero_window_exact (M : Nat → Nat → Int) (x : Nat → Nat → Int)
    (c : Nat → Int) (d : Int) (n : Nat) (hd : 0 < d)
    (boxes : ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, inBox 1 M i j)
    (initial : ∀ i ∈ List.range 2, x 0 i = 0)
    (bits : ∀ t, t < n → 0 ≤ c t ∧ c t ≤ 2)
    (step : ∀ t, t < n → ∀ i ∈ List.range 2,
      D*x (t+1) i = dot (List.range 2) (op D M i) (x t) + D*impulse d c t i)
    (t : Nat) (ht : t < n) :
    (∀ i ∈ List.range 2, 2*mag (x (t+1) i) ≤ d) ↔ c t = 0 := by
  have tail := beacon_cyber_tail M x c d n hd boxes initial bits step t ht
  constructor
  · intro good
    have nonneg := (bits t ht).1
    by_cases hz : c t = 0
    · exact hz
    · have positive : 1 ≤ c t := by omega
      have lowerInput : d ≤ c t*d := by
        simpa using Int.mul_le_mul_of_nonneg_right positive (Int.le_of_lt hd)
      have hi : 0 ∈ List.range 2 := by decide
      have hu : impulse d c t 0 = c t*d := by simp [impulse]
      have lower := mag_difference (x (t+1) 0) (x (t+1) 0-impulse d c t 0)
      have eq : x (t+1) 0 - (x (t+1) 0-impulse d c t 0) = impulse d c t 0 := by omega
      rw [eq, hu, mag_nonnegative_eq (by omega : 0 ≤ c t*d)] at lower
      have hg := good 0 hi
      have hr := tail 0 hi
      rw [hu] at hr
      omega
  · intro hc i hi
    have hu : impulse d c t i = 0 := by simp [impulse, hc]
    have h := tail i hi
    rw [hu, Int.sub_zero] at h
    omega

/-! ## 3. Exact evidence semantics and withdrawal -/

inductive Verdict where
  | pass | fail | hold | inconsistent
  deriving DecidableEq, Repr

def fromPossibility : Bool → Bool → Verdict
  | true, false => .pass
  | false, true => .fail
  | true, true => .hold
  | false, false => .inconsistent

def possible {W E : Type} (accepts : E → W → Bool) (live : List E) (w : W) : Bool :=
  live.all (fun e => accepts e w)

def goodPossible {W E : Type} (worlds : List W) (accepts : E → W → Bool)
    (good : W → Bool) (live : List E) : Bool :=
  worlds.any (fun w => possible accepts live w && good w)

def badPossible {W E : Type} (worlds : List W) (accepts : E → W → Bool)
    (good : W → Bool) (live : List E) : Bool :=
  worlds.any (fun w => possible accepts live w && !good w)

def review {W E : Type} (worlds : List W) (accepts : E → W → Bool)
    (good : W → Bool) (live : List E) : Verdict :=
  fromPossibility (goodPossible worlds accepts good live) (badPossible worlds accepts good live)

private theorem any_iff {W : Type} (f : W → Bool) (xs : List W) :
    xs.any f = true ↔ ∃ w ∈ xs, f w = true := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.any, Bool.or_eq_true, ih]
    constructor
    · rintro (ha | ⟨w, hw, hf⟩)
      · exact ⟨a, by simp, ha⟩
      · exact ⟨w, by simp [hw], hf⟩
    · rintro ⟨w, hw, hf⟩
      rcases List.mem_cons.mp hw with h | h
      · subst w; exact Or.inl hf
      · exact Or.inr ⟨w, h, hf⟩

private theorem all_iff {W : Type} (f : W → Bool) (xs : List W) :
    xs.all f = true ↔ ∀ w ∈ xs, f w = true := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.all, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨ha, hr⟩ w hw
      rcases List.mem_cons.mp hw with h | h
      · subst w; exact ha
      · exact hr w h
    · intro h
      exact ⟨h a (by simp), fun w hw => h w (by simp [hw])⟩

theorem pass_iff {W E : Type} (worlds : List W) (accepts : E → W → Bool)
    (good : W → Bool) (live : List E) :
    review worlds accepts good live = .pass ↔
      (∃ w ∈ worlds, possible accepts live w = true) ∧
      (∀ w ∈ worlds, possible accepts live w = true → good w = true) := by
  have g := any_iff (fun w => possible accepts live w && good w) worlds
  have b := any_iff (fun w => possible accepts live w && !good w) worlds
  constructor
  · intro h
    have hg : goodPossible worlds accepts good live = true := by
      cases hg' : goodPossible worlds accepts good live <;>
        cases hb' : badPossible worlds accepts good live <;> simp_all [review, fromPossibility]
    have hb : badPossible worlds accepts good live = false := by
      cases hb' : badPossible worlds accepts good live <;> simp_all [review, fromPossibility]
    obtain ⟨w, hw, hp⟩ := g.mp hg
    have hgood : possible accepts live w = true ∧ good w = true := by simpa using hp
    refine ⟨⟨w, hw, hgood.1⟩, ?_⟩
    intro w hw hp
    cases e : good w with
    | true => rfl
    | false =>
      have bad := b.mpr ⟨w, hw, by simp [hp, e]⟩
      change badPossible worlds accepts good live = true at bad
      rw [hb] at bad
      contradiction
  · rintro ⟨⟨w, hw, hp⟩, hall⟩
    have hg : goodPossible worlds accepts good live = true := g.mpr ⟨w, hw, by simp [hp, hall w hw hp]⟩
    have hb : badPossible worlds accepts good live = false := by
      cases h : badPossible worlds accepts good live with
      | false => rfl
      | true =>
        obtain ⟨v, hv, hh⟩ := b.mp h
        have p : possible accepts live v = true ∧ (!good v) = true := by simpa using hh
        have ok := hall v hv p.1
        have bad := p.2
        simp [ok] at bad
    simp [review, hg, hb, fromPossibility]

/-- All violating worlds must be excluded; an empty cell is not a success. -/
theorem evidence_hits_iff {W E : Type} (worlds : List W) (accepts : E → W → Bool)
    (good : W → Bool) (live : List E) :
    review worlds accepts good live = .pass ↔
      (∃ w ∈ worlds, ∀ e ∈ live, accepts e w = true) ∧
      (∀ w ∈ worlds, good w = false → ∃ e ∈ live, accepts e w = false) := by
  classical
  rw [pass_iff]
  constructor
  · rintro ⟨⟨w, hw, hp⟩, hg⟩
    refine ⟨⟨w, hw, (all_iff _ _).mp hp⟩, ?_⟩
    intro w hw bad
    by_cases h : ∃ e ∈ live, accepts e w = false
    · exact h
    · exfalso
      have hp : possible accepts live w = true := (all_iff _ _).mpr (by
        intro e he
        cases hval : accepts e w with
        | true => rfl
        | false => exact False.elim (h ⟨e, he, hval⟩))
      have ok := hg w hw hp
      rw [bad] at ok
      contradiction
  · rintro ⟨⟨w, hw, hp⟩, hits⟩
    refine ⟨⟨w, hw, (all_iff _ _).mpr hp⟩, ?_⟩
    intro w hw hp
    cases hval : good w with
    | true => rfl
    | false =>
      obtain ⟨e, he, bad⟩ := hits w hw hval
      have ok := (all_iff _ _).mp hp e he
      rw [bad] at ok
      contradiction

/-- The two possibility bits are the complete four-valued semantics. This
    extends pointwise to every authorized withdrawal subset, not just the present. -/
theorem verdict_exact_iff (g b g' b' : Bool) :
    fromPossibility g b = fromPossibility g' b' ↔ g = g' ∧ b = b' := by
  cases g <;> cases b <;> cases g' <;> cases b' <;> decide

theorem withdrawal_semantics_iff {E : Type} (allowed : List E → Prop)
    (g b g' b' : List E → Bool) :
    (∀ K, allowed K → fromPossibility (g K) (b K) = fromPossibility (g' K) (b' K)) ↔
    (∀ K, allowed K → g K = g' K ∧ b K = b' K) := by
  constructor
  · intro h K hK; exact (verdict_exact_iff _ _ _ _).mp (h K hK)
  · intro h K hK; exact (verdict_exact_iff _ _ _ _).mpr (h K hK)


/-- Enumerate retained subsequences of a finite evidence catalog. Keep catalog order. -/
def subsequences {E : Type} : List E → List (List E)
  | [] => [[]]
  | a :: rest => subsequences rest ++ (subsequences rest).map (a :: ·)

theorem mem_subsequences {E : Type} (K catalog : List E) :
    K ∈ subsequences catalog ↔ K.Sublist catalog := by
  induction catalog generalizing K with
  | nil => simp [subsequences]
  | cons a rest ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact (ih K).mp h |>.cons a
      · obtain ⟨L, hL, rfl⟩ := List.mem_map.mp h
        exact (ih L).mp hL |>.cons₂ a
    · intro h
      cases h with
      | cons _ h => exact List.mem_append_left _ ((ih K).mpr h)
      | cons₂ _ h =>
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, (ih _).mpr h, rfl⟩)

/-- Inclusion-minimal success in the order of retained catalog occurrences. -/
def MinimalSupport {E : Type} (P : List E → Bool) (K : List E) : Prop :=
  P K = true ∧ ∀ L, L.Sublist K → P L = true → L = K

def minimalSupportTest {E : Type} [DecidableEq E] (P : List E → Bool) (K : List E) : Bool :=
  P K && (subsequences K).all (fun L => !P L || decide (L = K))

theorem minimalSupportTest_iff {E : Type} [DecidableEq E] (P : List E → Bool) (K : List E) :
    minimalSupportTest P K = true ↔ MinimalSupport P K := by
  simp only [minimalSupportTest, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true, decide_eq_true_eq, mem_subsequences]
  constructor
  · rintro ⟨h, hm⟩
    refine ⟨h, ?_⟩
    intro L hL hp
    rcases hm L hL with hf | he
    · rw [hp] at hf; contradiction
    · exact he
  · rintro ⟨h, hm⟩
    refine ⟨h, ?_⟩
    intro L hL
    cases hp : P L with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hm L hL hp)

def minimalSupports {E : Type} [DecidableEq E] (P : List E → Bool)
    (catalog : List E) : List (List E) :=
  (subsequences catalog).filter (minimalSupportTest P)

theorem mem_minimalSupports {E : Type} [DecidableEq E] (P : List E → Bool)
    (K catalog : List E) :
    K ∈ minimalSupports P catalog ↔ K.Sublist catalog ∧ MinimalSupport P K := by
  simp [minimalSupports, mem_subsequences, minimalSupportTest_iff]

theorem exists_minimal_support {E : Type} (P : List E → Bool) (K : List E)
    (hp : P K = true) : ∃ L, L.Sublist K ∧ MinimalSupport P L := by
  classical
  have go : ∀ n, ∀ K : List E, K.length = n → P K = true →
      ∃ L, L.Sublist K ∧ MinimalSupport P L := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro K hlen hp
      by_cases h : ∃ L, L.Sublist K ∧ P L = true ∧ L ≠ K
      · obtain ⟨L, hsub, hP, hne⟩ := h
        have hlt : L.length < n := by
          have hle := hsub.length_le
          have hn : L.length ≠ K.length := fun e => hne (hsub.eq_of_length e)
          omega
        obtain ⟨M, hM, hmin⟩ := ih L.length hlt L rfl hP
        exact ⟨M, hM.trans hsub, hmin⟩
      · refine ⟨K, .refl _, hp, ?_⟩
        intro L hL hP
        apply Classical.byContradiction
        intro hne
        exact h ⟨L, hL, hP, hne⟩
  exact go K.length K rfl hp

/-- An executable finite support family exactly represents an upward predicate
    under every withdrawal from the catalog. No size or time bound is asserted. -/
theorem finite_support_representation {E : Type} [DecidableEq E]
    (P : List E → Bool) (catalog K : List E) (hK : K.Sublist catalog)
    (upward : ∀ L K, L.Sublist K → P L = true → P K = true) :
    P K = true ↔ ∃ M ∈ minimalSupports P catalog, M.Sublist K := by
  constructor
  · intro h
    obtain ⟨M, hm, minimal⟩ := exists_minimal_support P K h
    exact ⟨M, (mem_minimalSupports _ _ _).mpr ⟨hm.trans hK, minimal⟩, hm⟩
  · rintro ⟨M, hm, sub⟩
    exact upward M K sub ((mem_minimalSupports _ _ _).mp hm).2.1

theorem minimal_support_antichain {E : Type} [DecidableEq E]
    (P : List E → Bool) (catalog L K : List E)
    (hL : L ∈ minimalSupports P catalog) (hK : K ∈ minimalSupports P catalog)
    (sub : L.Sublist K) : L = K := by
  exact ((mem_minimalSupports _ _ _).mp hK).2.2 L sub
    ((mem_minimalSupports _ _ _).mp hL).2.1

/-- On the declared finite catalog, two upward response functions agree exactly
    iff their canonical minimal supports agree as sets (list order is immaterial). -/
theorem support_semantics_iff {E : Type} [DecidableEq E]
    (P Q : List E → Bool) (catalog : List E)
    (upP : ∀ L K, L.Sublist K → P L = true → P K = true)
    (upQ : ∀ L K, L.Sublist K → Q L = true → Q K = true) :
    (∀ K, K.Sublist catalog → P K = Q K) ↔
    (∀ M, M ∈ minimalSupports P catalog ↔ M ∈ minimalSupports Q catalog) := by
  constructor
  · intro eq M
    rw [mem_minimalSupports, mem_minimalSupports]
    constructor
    · rintro ⟨sub, hp, minP⟩
      refine ⟨sub, (eq M sub) ▸ hp, ?_⟩
      intro L hL hQ
      exact minP L hL ((eq L (hL.trans sub)).symm ▸ hQ)
    · rintro ⟨sub, hq, minQ⟩
      refine ⟨sub, (eq M sub).symm ▸ hq, ?_⟩
      intro L hL hP
      exact minQ L hL ((eq L (hL.trans sub)) ▸ hP)
  · intro eq K hK
    have hp := finite_support_representation P catalog K hK upP
    have hq := finite_support_representation Q catalog K hK upQ
    have e : P K = true ↔ Q K = true := by
      rw [hp, hq]
      constructor
      · rintro ⟨M, hm, sub⟩; exact ⟨M, (eq M).mp hm, sub⟩
      · rintro ⟨M, hm, sub⟩; exact ⟨M, (eq M).mpr hm, sub⟩
    cases p : P K <;> cases q : Q K <;> simp_all

/-- No compatible target world. The target may be good or bad; both are needed. -/
def excludes {W E : Type} (worlds : List W) (accepts : E → W → Bool)
    (target : W → Bool) (K : List E) : Bool :=
  !(worlds.any (fun w => possible accepts K w && target w))

theorem excludes_upward {W E : Type} (worlds : List W) (accepts : E → W → Bool)
    (target : W → Bool) (L K : List E) (sub : L.Sublist K)
    (h : excludes worlds accepts target L = true) : excludes worlds accepts target K = true := by
  simp [excludes, List.any_eq_false] at h ⊢
  intro w hw hK
  have hL : possible accepts L w = true := by
    apply List.all_eq_true.mpr
    intro e he
    exact List.all_eq_true.mp hK e (sub.subset he)
  exact h w hw hL

/-- The two finite minimal-support families reconstruct all four verdicts.
    This is relative to one ordered catalog, world model, and claim. -/
theorem four_verdicts_from_supports {W E : Type} [DecidableEq E]
    (worlds : List W) (accepts : E → W → Bool) (good : W → Bool)
    (catalog K : List E) (hK : K.Sublist catalog) :
    (goodPossible worlds accepts good K = false ↔
      ∃ M ∈ minimalSupports (excludes worlds accepts good) catalog, M.Sublist K) ∧
    (badPossible worlds accepts good K = false ↔
      ∃ M ∈ minimalSupports (excludes worlds accepts (fun w => !good w)) catalog, M.Sublist K) := by
  constructor
  · simpa [excludes, goodPossible] using
      finite_support_representation (excludes worlds accepts good) catalog K hK
        (excludes_upward worlds accepts good)
  · simpa [excludes, badPossible] using
      finite_support_representation (excludes worlds accepts (fun w => !good w)) catalog K hK
        (excludes_upward worlds accepts (fun w => !good w))


/-! ## 4. One certificate semantics, generated duties, and responsibility history -/

namespace Lifecycle
open ResponsibilityOS.Lineage

/-- An enrolled review is attached to the actual owner, scope and generation.
    Historical closure is handled by the upstream authorized lineage. -/
def enroll (old : Epoch) (d : Duty) (same : d.generation = old.generation)
    (v : Verdict) : Epoch :=
  ⟨old.generation, if v = .pass then old.duties else d :: old.duties, by
    intro e he
    by_cases hp : v = .pass
    · exact old.inGeneration e (by simpa [hp] using he)
    · have hmem : e = d ∨ e ∈ old.duties := by simpa [hp] using he
      rcases hmem with h | h
      · simpa [h] using same
      · exact old.inGeneration e h⟩

theorem old_preserved (old : Epoch) (d : Duty) (same : d.generation = old.generation)
    (v : Verdict) (e : Duty) (he : e ∈ old.duties) : e ∈ (enroll old d same v).duties := by
  by_cases hp : v = .pass <;> simp [enroll, hp, he]

theorem new_duty (old : Epoch) (d : Duty) (same : d.generation = old.generation)
    (v : Verdict) (h : v ≠ .pass) : d ∈ (enroll old d same v).duties := by
  simp [enroll, h]

/-- Boundaries may change rules, evidence, model or owner. Their verified
    credentials are separate primitive facts. Neither a favorable number nor
    current proof recovery closes an existing review duty. -/
structure Binding where
  origin : String
  subject : String
  action : String
  owner : String
  model : String
  calibration : String
  rule : String
  generation : Nat
  deriving DecidableEq, Repr

inductive CredentialKind where
  | attribution | authority | approval | authenticity | execution | effect | resource
  deriving DecidableEq, Repr

structure Credential where
  kind : CredentialKind
  binding : Binding
  identity : String
  body : String
  live : Bool
  trusted : Bool
  asserted : Bool
  deriving DecidableEq, Repr

structure GateRecords where
  binding : Binding
  records : List Credential

def ready (g : GateRecords) : Prop :=
  ∀ k : CredentialKind, ∃ c ∈ g.records, c.kind = k ∧ c.binding = g.binding ∧
    c.live = true ∧ c.trusted = true ∧ c.asserted = true

structure Snapshot (E : Type) where
  binding : Binding
  live : List E
  deriving DecidableEq, Repr

structure Packet (E : Type) where
  snapshot : Snapshot E
  verdict : Verdict
  deriving DecidableEq, Repr

/-- The receiver supplies the current world model, scope and full evidence identities.
    The wire packet never supplies its own trust premises. -/
def issue {W E : Type} (worlds : List W) (accepts : E → W → Bool) (good : W → Bool)
    (current : Snapshot E) : Packet E :=
  ⟨current, review worlds accepts good current.live⟩

def verify {W E : Type} [DecidableEq E] (worlds : List W) (accepts : E → W → Bool)
    (good : W → Bool) (current : Snapshot E) (p : Packet E) : Bool :=
  decide (p = issue worlds accepts good current)

theorem verified_current {W E : Type} [DecidableEq E] (worlds : List W)
    (accepts : E → W → Bool) (good : W → Bool) (current : Snapshot E) (p : Packet E)
    (ok : verify worlds accepts good current p = true) :
    p = issue worlds accepts good current := of_decide_eq_true ok

theorem stale_rejected {W E : Type} [DecidableEq E] (worlds : List W)
    (accepts : E → W → Bool) (good : W → Bool) (old current : Snapshot E)
    (changed : old ≠ current) (p : Packet E) (oldBinding : p.snapshot = old) :
    verify worlds accepts good current p = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := congrArg Packet.snapshot (verified_current worlds accepts good current p ok)
  change p.snapshot = current at h
  exact changed (oldBinding.symm.trans h)

/-- Prefix code for one character list. Each character has a `1` tag; `0`
    terminates the field. Literal `0` and `1` characters remain unambiguous. -/
private def fieldCode : List Char → List Char
  | [] => ['0']
  | c :: cs => '1' :: c :: fieldCode cs

private def splitField : List Char → List Char × List Char
  | '0' :: rest => ([], rest)
  | '1' :: c :: rest =>
    let parsed := splitField rest
    (c :: parsed.1, parsed.2)
  | xs => ([], xs)

private theorem splitField_code (s rest : List Char) :
    splitField (fieldCode s ++ rest) = (s, rest) := by
  induction s with
  | nil => simp [fieldCode, splitField]
  | cons c cs ih => simp [fieldCode, splitField, ih]

private def pairCode (a b : String) : String :=
  String.mk (fieldCode a.data ++ b.data)

private def splitCode (s : String) : String × String :=
  let parsed := splitField s.data
  (String.mk parsed.1, String.mk parsed.2)

private theorem splitCode_pairCode (a b : String) :
    splitCode (pairCode a b) = (a, b) := by
  cases a; cases b
  simp [splitCode, pairCode, splitField_code]

private theorem pairCode_inj {a b c d : String} (h : pairCode a b = pairCode c d) :
    a = c ∧ b = d := by
  have eq : (a,b) = (c,d) := by
    simpa only [splitCode_pairCode] using congrArg splitCode h
  exact Prod.mk.inj eq

/-- A lossless task encoding. This is an encoding, not a cryptographic hash.
    The generation is also retained as the typed `Duty.generation` field. -/
def bindingTask (b : Binding) : String :=
  pairCode b.origin (pairCode b.subject (pairCode b.action (pairCode b.owner
    (pairCode b.model (pairCode b.calibration b.rule)))))

def dutyFor (b : Binding) : Duty :=
  ⟨b.subject, b.generation, b.owner, bindingTask b⟩

/-- Distinct typed bindings cannot be identified by the upstream String adapter. -/
theorem dutyFor_injective {a b : Binding} (h : dutyFor a = dutyFor b) : a = b := by
  have hg : a.generation = b.generation := congrArg Duty.generation h
  have ht : bindingTask a = bindingTask b := congrArg Duty.task h
  obtain ⟨ho, ht⟩ := pairCode_inj ht
  obtain ⟨hs, ht⟩ := pairCode_inj ht
  obtain ⟨ha, ht⟩ := pairCode_inj ht
  obtain ⟨hw, ht⟩ := pairCode_inj ht
  obtain ⟨hm, ht⟩ := pairCode_inj ht
  obtain ⟨hc, hr⟩ := pairCode_inj ht
  cases a; cases b
  simp_all


def finalizable (v : Verdict) (e : Epoch) (g : GateRecords) : Prop :=
  v = .pass ∧ e.duties = [] ∧ ready g

/-- Exact finite-world semantics plus independent lineage, with a semantic
    bridge supplied by a derived numerical equivalence (see the concrete bridge).
    The local history begins after generated reviews have been enrolled. -/
theorem boundary_end_to_end {W E : Type} (worlds : List W)
    (accepts : E → W → Bool) (good : W → Bool) (live : List E) (claim : W → Prop)
    (bridge : ∀ w ∈ worlds, good w = true ↔ claim w)
    (old last : Epoch) (d : Duty) (same : d.generation = old.generation)
    (policy : Policy) (g : GateRecords)
    (history : History policy (enroll old d same (review worlds accepts good live)) last) :
    (review worlds accepts good live = .pass →
      (∃ w ∈ worlds, possible accepts live w = true) ∧
      (∀ w ∈ worlds, possible accepts live w = true → claim w)) ∧
    (review worlds accepts good live ≠ .pass → ∃ endpoint,
      Follows history (.openDuty d) endpoint ∧ Sound policy last endpoint) ∧
    (∀ e ∈ old.duties, ∃ endpoint,
      Follows history (.openDuty e) endpoint ∧ Sound policy last endpoint) ∧
    (finalizable (review worlds accepts good live)
      (enroll old d same (review worlds accepts good live)) g →
      (∀ w ∈ worlds, possible accepts live w = true → claim w) ∧ old.duties = [] ∧ ready g) := by
  have goodSound (ok : review worlds accepts good live = .pass) :
      (∃ w ∈ worlds, possible accepts live w = true) ∧
      (∀ w ∈ worlds, possible accepts live w = true → claim w) := by
    obtain ⟨existsW, allW⟩ := (pass_iff worlds accepts good live).mp ok
    exact ⟨existsW, fun w hw hp => (bridge w hw).mp (allW w hw hp)⟩
  refine ⟨goodSound, ?_, ?_, ?_⟩
  · intro bad
    exact history_has_endpoint history (new_duty old d same _ bad)
  · intro e he
    exact history_has_endpoint history (old_preserved old d same _ e he)
  · rintro ⟨ok, empty, gates⟩
    refine ⟨(goodSound ok).2, ?_, gates⟩
    simpa [enroll, ok] using empty

/-- The concrete numerical bridge is derived from the upstream matrix boxes.
    The candidate list is over full trajectories. Correlations are retained by
    filtering those trajectories, never by independently multiplying marginals. -/
structure CyberWorld (n : Nat) where
  M : Nat → Nat → Int
  x : Nat → Nat → Int
  c : Nat → Int
  d : Int
  positive : 0 < d
  boxes : ∀ i ∈ List.range 2, ∀ j ∈ List.range 2, inBox 1 M i j
  initial : ∀ i ∈ List.range 2, x 0 i = 0
  bits : ∀ t, t < n → 0 ≤ c t ∧ c t ≤ 2
  step : ∀ t, t < n → ∀ i ∈ List.range 2,
    D*x (t+1) i = dot (List.range 2) (op D M i) (x t) + D*impulse d c t i

def cyberGood {n : Nat} (t : Nat) (w : CyberWorld n) : Bool := decide (w.c t ≤ 1)

def cyberClaim {n : Nat} (t : Nat) (w : CyberWorld n) : Prop :=
  ∀ i ∈ List.range 2, 2*mag (w.x (t+1) i) ≤ 3*w.d

theorem cyber_bridge {n : Nat} (t : Nat) (ht : t < n) (w : CyberWorld n) :
    cyberGood t w = true ↔ cyberClaim t w := by
  have h := beacon_cyber_window_exact w.M w.x w.c w.d n w.positive w.boxes w.initial w.bits w.step t ht
  simpa [cyberGood, cyberClaim] using h.symm

/-- Actual Beacon numerical conclusion feeds evidence evaluation and then the
    lineage theorem. No desired assurance verdict is supplied as a premise. -/
theorem beacon_lifecycle {E : Type} {n : Nat} (t : Nat) (ht : t < n)
    (worlds : List (CyberWorld n)) (accepts : E → CyberWorld n → Bool) (live : List E)
    (old last : Epoch) (d : Duty) (same : d.generation = old.generation)
    (policy : Policy) (g : GateRecords)
    (history : History policy (enroll old d same (review worlds accepts (cyberGood t) live)) last) :
    (review worlds accepts (cyberGood t) live = .pass →
      (∃ w ∈ worlds, possible accepts live w = true) ∧
      (∀ w ∈ worlds, possible accepts live w = true → cyberClaim t w)) ∧
    (review worlds accepts (cyberGood t) live ≠ .pass → ∃ endpoint,
      Follows history (.openDuty d) endpoint ∧ Sound policy last endpoint) ∧
    (∀ e ∈ old.duties, ∃ endpoint,
      Follows history (.openDuty e) endpoint ∧ Sound policy last endpoint) ∧
    (finalizable (review worlds accepts (cyberGood t) live)
      (enroll old d same (review worlds accepts (cyberGood t) live)) g →
      (∀ w ∈ worlds, possible accepts live w = true → cyberClaim t w) ∧ old.duties = [] ∧ ready g) :=
  boundary_end_to_end worlds accepts (cyberGood t) live (cyberClaim t)
    (fun w _ => cyber_bridge t ht w) old last d same policy g history

/-- Receiver theorem: a stale binding is rejected, the numerical theorem supplies
    the claim, and actual bound credential records are necessary for finalization. -/
theorem receive_beacon {E : Type} [DecidableEq E] {n : Nat} (t : Nat) (ht : t < n)
    (worlds : List (CyberWorld n)) (accepts : E → CyberWorld n → Bool)
    (current : Snapshot E) (packet : Packet E)
    (verified : verify worlds accepts (cyberGood t) current packet = true)
    (old last : Epoch) (same : current.binding.generation = old.generation)
    (policy : Policy) (g : GateRecords) (bound : g.binding = current.binding)
    (history : History policy (enroll old (dutyFor current.binding) same packet.verdict) last) :
    (packet.verdict = .pass →
      (∃ w ∈ worlds, possible accepts current.live w = true) ∧
      (∀ w ∈ worlds, possible accepts current.live w = true → cyberClaim t w)) ∧
    (packet.verdict ≠ .pass → ∃ endpoint,
      Follows history (.openDuty (dutyFor current.binding)) endpoint ∧ Sound policy last endpoint) ∧
    (∀ e ∈ old.duties, ∃ endpoint,
      Follows history (.openDuty e) endpoint ∧ Sound policy last endpoint) ∧
    (finalizable packet.verdict (enroll old (dutyFor current.binding) same packet.verdict) g →
      (∀ w ∈ worlds, possible accepts current.live w = true → cyberClaim t w) ∧
      old.duties = [] ∧ (∀ k : CredentialKind, ∃ c ∈ g.records,
        c.kind = k ∧ c.binding = current.binding ∧ c.live = true ∧
        c.trusted = true ∧ c.asserted = true)) := by
  have eq := verified_current worlds accepts (cyberGood t) current packet verified
  subst packet
  have h := beacon_lifecycle t ht worlds accepts current.live old last
    (dutyFor current.binding) same policy g history
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro final
  obtain ⟨hc, he, hg⟩ := h.2.2.2 final
  exact ⟨hc, he, by simpa [ready, bound] using hg⟩

/-- A run may contain arbitrarily many checked boundaries. Each step moves to an
    enrolled target epoch; subsequent proof recovery does not silently close duties.
    A fixed origin is a scope condition, not a claim that rules never change. -/
inductive Run (E : Type) [DecidableEq E] (n : Nat) (policy : Policy) (origin : String) : Epoch → Epoch → Type where
  | done {e : Epoch} : Run E n policy origin e e
  | next {old raw last : Epoch}
      (t : Nat) (ht : t < n) (worlds : List (CyberWorld n))
      (accepts : E → CyberWorld n → Bool) (current : Snapshot E) (packet : Packet E)
      (verified : verify worlds accepts (cyberGood t) current packet = true)
      (same : current.binding.generation = raw.generation)
      (fixedOrigin : current.binding.origin = origin)
      (advance : Step policy old (enroll raw (dutyFor current.binding) same packet.verdict))
      (tail : Run E n policy origin (enroll raw (dutyFor current.binding) same packet.verdict) last) :
      Run E n policy origin old last

def Run.toHistory {E : Type} [DecidableEq E] {n : Nat} {p : Policy} {origin : String} {old last : Epoch} :
    Run E n p origin old last → History p old last
  | .done => .done
  | .next _ _ _ _ _ _ _ _ _ advance tail => .next advance tail.toHistory

theorem run_old_duty {E : Type} [DecidableEq E] {n : Nat} {p : Policy} {origin : String} {old last : Epoch}
    (run : Run E n p origin old last) (e : Duty) (he : e ∈ old.duties) :
    ∃ endpoint, Follows run.toHistory (.openDuty e) endpoint ∧ Sound p last endpoint :=
  history_has_endpoint run.toHistory he

/-- At each checked boundary in a run, a newly generated duty has a traceable
    endpoint through the whole suffix. This applies also to each split branch
    by the upstream each_branch_continues theorem. -/
theorem run_new_duty {E : Type} [DecidableEq E] {n : Nat} {p : Policy} {origin : String} {raw last : Epoch}
    (b : Binding) (same : b.generation = raw.generation) (v : Verdict) (bad : v ≠ .pass)
    (tail : Run E n p origin (enroll raw (dutyFor b) same v) last) :
    ∃ endpoint, Follows tail.toHistory (.openDuty (dutyFor b)) endpoint ∧ Sound p last endpoint :=
  history_has_endpoint tail.toHistory (new_duty raw (dutyFor b) same v bad)

/-- Every boundary retains its declared origin; a verified PASS has nonempty
    current evidence semantics and the actual Beacon numerical guarantee; a
    non-PASS duty reaches a sound endpoint through the entire recorded suffix. -/
def Run.EveryBoundarySound {E : Type} [DecidableEq E] {n : Nat} {p : Policy}
    {origin : String} {old last : Epoch} : Run E n p origin old last → Prop
  | .done => True
  | .next t _ worlds accepts current packet _ _ _ _ tail =>
    current.binding.origin = origin ∧
    (packet.verdict = .pass →
      (∃ w ∈ worlds, possible accepts current.live w = true) ∧
      (∀ w ∈ worlds, possible accepts current.live w = true → cyberClaim t w)) ∧
    (packet.verdict ≠ .pass → ∃ endpoint,
      Follows tail.toHistory (.openDuty (dutyFor current.binding)) endpoint ∧
      Sound p last endpoint) ∧
    tail.EveryBoundarySound

theorem run_every_boundary_sound {E : Type} [DecidableEq E] {n : Nat} {p : Policy}
    {origin : String} {old last : Epoch} (run : Run E n p origin old last) :
    run.EveryBoundarySound := by
  induction run with
  | done => trivial
  | next t ht worlds accepts current packet verified same fixedOrigin advance tail ih =>
    refine ⟨fixedOrigin, ?_, ?_, ih⟩
    · intro passed
      have verifiedEq := verified_current worlds accepts (cyberGood t) current packet verified
      have verdictEq : packet.verdict = review worlds accepts (cyberGood t) current.live :=
        congrArg Packet.verdict verifiedEq
      obtain ⟨nonempty, every⟩ :=
        (pass_iff worlds accepts (cyberGood t) current.live).mp (verdictEq.symm.trans passed)
      exact ⟨nonempty, fun w hw hp => (cyber_bridge t ht w).mp (every w hw hp)⟩
    · intro bad
      exact run_new_duty current.binding same packet.verdict bad tail

/-- A single theorem covers every numerical/evidence boundary and the complete
    lineage of every duty already open when the arbitrary finite run began. -/
theorem run_guarantee_responsibility {E : Type} [DecidableEq E] {n : Nat} {p : Policy}
    {origin : String} {old last : Epoch} (run : Run E n p origin old last) :
    run.EveryBoundarySound ∧
    (∀ e ∈ old.duties, ∃ endpoint,
      Follows run.toHistory (.openDuty e) endpoint ∧ Sound p last endpoint) :=
  ⟨run_every_boundary_sound run, fun e he => run_old_duty run e he⟩


/-- Nonvacuity: actual integer-grid trajectories in the published Beacon boxes,
    with both passing and violating cases, not a premise postulating Claim. -/
def oneStepWorld (c : Int) (hc : 0 ≤ c ∧ c ≤ 2) : CyberWorld 1 := by
  refine ⟨ResponsibilityOS.CrossAssurance.Concrete.witnessMatrix,
    (fun t i => if t = 0 then 0 else impulse 1 (fun _ => c) 0 i),
    (fun _ => c), 1, by decide, ResponsibilityOS.CrossAssurance.Concrete.witness_boxes,
    ?_, ?_, ?_⟩
  · intro i _; simp
  · intro t _; exact hc
  · intro t ht i _
    have eq : t = 0 := by omega
    subst t
    simp [dot, ResponsibilityOS.RowMargin.total, List.range_succ]

example : cyberClaim 0 (oneStepWorld 0 (by decide)) :=
  (cyber_bridge 0 (by decide) _).mp (by decide)
example : ¬ cyberClaim 0 (oneStepWorld 2 (by decide)) := by
  intro h
  have h' := (cyber_bridge 0 (by decide) _).mpr h
  change false = true at h'
  contradiction


/-! ## A nontrivial finite operational instance of the same numerical semantics

Two independent trusted input observations support the same physical claim.
The duty latch survives proof restoration. The small control machine does not
replace the typed, potentially growing lineage archive above. Its events carry
an abstract checked authorization; no real-world credential authentication is
claimed by this fixture.
-/
def controlWorlds : List (CyberWorld 1) :=
  [oneStepWorld 0 (by decide), oneStepWorld 1 (by decide), oneStepWorld 2 (by decide)]

def inputEvidence (e : Bool) (w : CyberWorld 1) : Bool :=
  if e then decide (w.c 0 = 0) else decide (w.c 0 ≤ 1)

-- ((direct evidence, alternative evidence), (duty latch, owner))
abbrev Control := (Bool × Bool) × (Bool × Bool)

def controlLive (s : Control) : List Bool :=
  (if s.1.1 then [false] else []) ++ (if s.1.2 then [true] else [])

def controlVerdict (s : Control) : Verdict :=
  review controlWorlds inputEvidence (cyberGood 0) (controlLive s)

inductive ControlEvent where
  | withdrawDirect | withdrawAlternative | restoreDirect | restoreAlternative
  | closeAt (authorized : Bool) (owner : Bool)
  | handoff (authorized : Bool) (owner : Bool)
  deriving DecidableEq, Repr

def controlStep (s : Control) (a : ControlEvent) : Control :=
  let r : Control := match a with
    | .withdrawDirect => ((false,s.1.2),s.2)
    | .withdrawAlternative => ((s.1.1,false),s.2)
    | .restoreDirect => ((true,s.1.2),s.2)
    | .restoreAlternative => ((s.1.1,true),s.2)
    | .closeAt authorized owner =>
      if authorized = true ∧ owner = s.2.2 ∧ controlVerdict s = .pass
      then (s.1,(false,s.2.2)) else s
    | .handoff authorized owner =>
      if authorized = true then (s.1,(s.2.1,owner)) else s
  (r.1,(r.2.1 || decide (controlVerdict r ≠ .pass),r.2.2))

def controlMachine : Semantics (Control × Nat) ControlEvent (Verdict × Bool × Bool) :=
  ⟨fun s a => (controlStep s.1 a,s.2+1),
    fun s => (controlVerdict s.1,s.1.2.1,s.1.2.2)⟩

def controlReport (s : Control × Nat) (o : Control) : Prop := s.1 = o

theorem control_future (s t : Control × Nat) (same : s.1 = t.1) :
    FutureEq controlMachine s t := by
  funext w
  induction w generalizing s t with
  | nil => exact congrArg (fun c : Control => (controlVerdict c,c.2.1,c.2.2)) same
  | cons a rest ih =>
    apply ih
    change controlStep s.1 a = controlStep t.1 a
    rw [same]


/-- Executable four-bit encoding of the evidence/obligation/owner state. -/
def controlCode (c : Control) : Fin 16 :=
  ⟨(if c.1.1 then 8 else 0) + (if c.1.2 then 4 else 0) +
    (if c.2.1 then 2 else 0) + (if c.2.2 then 1 else 0), by
    rcases c with ⟨⟨a,b⟩,⟨d,e⟩⟩
    cases a <;> cases b <;> cases d <;> cases e <;> decide⟩

/-- Executable decoding of the four retained bits. -/
def decodeControl (i : Fin 16) : Control :=
  ((decide (i.val / 8 % 2 = 1), decide (i.val / 4 % 2 = 1)),
    (decide (i.val / 2 % 2 = 1), decide (i.val % 2 = 1)))

theorem decode_control_code (c : Control) : decodeControl (controlCode c) = c := by
  rcases c with ⟨⟨a,b⟩,⟨d,e⟩⟩
  cases a <;> cases b <;> cases d <;> cases e <;> rfl

/-- This concrete realizer is executable; its construction does not use the
    noncomputable representative selection of the general existence theorem.
    The unbounded nuisance counter is omitted because it affects no output. -/
def controlRealizer : Realizer controlMachine controlReport 16 where
  encode s := controlCode s.1
  update i a := controlCode (controlStep (decodeControl i) a)
  output i := (controlVerdict (decodeControl i),
    (decodeControl i).2.1, (decodeControl i).2.2)
  decode o := some (controlCode o)
  output_ok s := by
    change (controlVerdict (decodeControl (controlCode s.1)),
      (decodeControl (controlCode s.1)).2.1,
      (decodeControl (controlCode s.1)).2.2) = _
    rw [decode_control_code]
    rfl
  update_ok s a := by
    change controlCode (controlStep (decodeControl (controlCode s.1)) a) = _
    rw [decode_control_code]
    rfl
  decode_ok s o h := by
    exact congrArg (fun c => some (controlCode c)) h.symm
  empty_ok o h := False.elim (h ⟨(o,0),rfl⟩)

theorem control_realizer_constructive :
    Nonempty (Realizer controlMachine controlReport 16) := ⟨controlRealizer⟩

theorem beacon_control_finite_realizer :
    (∃ n, Nonempty (Realizer controlMachine controlReport n)) ∧ TotalReports controlReport :=
  ⟨⟨16, ⟨controlRealizer⟩⟩, fun s => ⟨s.1, rfl⟩⟩

/-- The finite operational model uses the actual numerical theorem, not merely
    an independent illustrative classifier. -/
theorem control_pass_sound (s : Control) (h : controlVerdict s = .pass) :
    ∀ w ∈ controlWorlds, possible inputEvidence (controlLive s) w = true → cyberClaim 0 w := by
  intro w hw hp
  have hg := ((pass_iff controlWorlds inputEvidence (cyberGood 0) (controlLive s)).mp h).2 w hw hp
  exact (cyber_bridge 0 (by decide) w).mp hg

/-- A pass returned by the executable finite realizer has the same Beacon-derived
    numerical meaning as the evidence evaluator, without assuming that meaning. -/
theorem control_realizer_pass_sound (s : Control × Nat)
    (h : (controlRealizer.output (controlRealizer.encode s)).1 = .pass) :
    ∀ w ∈ controlWorlds,
      possible inputEvidence (controlLive s.1) w = true → cyberClaim 0 w := by
  have output_eq := congrArg Prod.fst (controlRealizer.output_ok s)
  have pass : controlVerdict s.1 = .pass := output_eq.symm.trans h
  exact control_pass_sound s.1 pass


private def initialControl : Control := ((true,true),(false,false))
private def afterOne : Control := controlStep initialControl .withdrawDirect
private def afterBoth : Control := controlStep afterOne .withdrawAlternative
private def afterRestore : Control := controlStep afterBoth .restoreDirect

example : controlVerdict afterOne = .pass ∧ afterOne.2.1 = false := by decide
example : controlVerdict afterBoth = .hold ∧ afterBoth.2.1 = true := by decide
example : controlVerdict afterRestore = .pass ∧ afterRestore.2.1 = true := by decide
example : (controlStep afterRestore (.closeAt false false)).2.1 = true := by decide
example : (controlStep afterRestore (.closeAt true true)).2.1 = true := by decide
example : (controlStep afterRestore (.closeAt true false)).2.1 = false := by decide
example : (controlStep afterBoth (.handoff true true)).2 = (true,true) := by decide

private def controlOwnerName (owner : Bool) : String := if owner then "owner-B" else "owner-A"

/-- This fixture has one fixed numerical rule and one review scope. Full source
    epochs and event records are retained in its external lineage archive. -/
def controlDuty (generation : Nat) (owner : Bool) : Duty :=
  ⟨"Beacon-control-fixture", generation, controlOwnerName owner,
    "cyber-one-step:2|x|<=3d:review"⟩

def controlEpoch (generation : Nat) (s : Control) : Epoch :=
  ⟨generation, if s.2.1 then [controlDuty generation s.2.2] else [], by
    intro d hd
    cases h : s.2.1 <;> simp [h] at hd
    subst d
    rfl⟩

/-- Independently recorded inputs to an operational transition. The authorization
    Boolean is an externally checked fact, not a credential authentication proof. -/
structure ControlRecord where
  generation : Nat
  before : Control
  event : ControlEvent
  deriving DecidableEq, Repr

def controlCloseAllowed (r : ControlRecord) : Prop :=
  r.event = .closeAt true r.before.2.2 ∧ controlVerdict r.before = .pass

def controlOwnerAllowed (r : ControlRecord) (owner : Bool) : Prop :=
  owner = r.before.2.2 ∨ r.event = .handoff true owner

/-- Explicit record-based policy: every transfer retains the fixed task and scope,
    advances exactly one generation, and retains its owner unless a checked
    handoff permits the new owner. Closure needs the source owner's checked
    authorization and the source rule's current PASS. -/
def controlArchivePolicy (records : List ControlRecord) : Policy where
  transfer token source targets :=
    ∃ r ∈ records, token = "carry" ∧
      source = controlDuty r.generation r.before.2.2 ∧
      ∃ owner, controlOwnerAllowed r owner ∧
        (∀ d, targets d ↔ d = controlDuty (r.generation+1) owner)
  close token source generation :=
    ∃ r ∈ records, token = "close" ∧
      source = controlDuty r.generation r.before.2.2 ∧
      generation = r.generation+1 ∧ controlCloseAllowed r

private theorem control_owner_allowed (g : Nat) (s : Control) (a : ControlEvent) :
    controlOwnerAllowed ⟨g,s,a⟩ (controlStep s a).2.2 := by
  unfold controlOwnerAllowed
  dsimp only
  rcases s with ⟨⟨d,e⟩,⟨l,o⟩⟩
  cases d <;> cases e <;> cases l <;> cases o <;> cases a with
  | withdrawDirect => decide
  | withdrawAlternative => decide
  | restoreDirect => decide
  | restoreAlternative => decide
  | closeAt authorized owner => cases authorized <;> cases owner <;> decide
  | handoff authorized owner => cases authorized <;> cases owner <;> decide

/-- Losing the review latch is possible only by a checked source-owner closure
    after the same concrete numerical/evidence rule passes. -/
theorem control_drop_requires_close (g : Nat) (s : Control) (a : ControlEvent)
    (old : s.2.1 = true) (closed : (controlStep s a).2.1 = false) :
    controlCloseAllowed ⟨g,s,a⟩ := by
  unfold controlCloseAllowed
  dsimp only
  rcases s with ⟨⟨d,e⟩,⟨l,o⟩⟩
  cases d <;> cases e <;> cases l <;> cases o <;> cases a with
  | withdrawDirect => contradiction
  | withdrawAlternative => contradiction
  | restoreDirect => contradiction
  | restoreAlternative => contradiction
  | closeAt authorized owner =>
    cases authorized <;> cases owner <;> first | contradiction | decide
  | handoff authorized owner =>
    cases authorized <;> cases owner <;> contradiction

/-- Every event of the finite control machine has a concrete authorized lineage
    step under the independently checkable archive policy. -/
def controlLineageStep (records : List ControlRecord) (r : ControlRecord)
    (recorded : r ∈ records) :
    Step (controlArchivePolicy records) (controlEpoch r.generation r.before)
      (controlEpoch (r.generation+1) (controlStep r.before r.event)) := by
  let next := controlStep r.before r.event
  let source := controlDuty r.generation r.before.2.2
  let target := controlDuty (r.generation+1) next.2.2
  let act : Action := if next.2.1 then .transfer "carry" [target] else .close "close"
  refine ⟨rfl, (fun d => if r.before.2.1 = true ∧ d = source then some act else none), ?_, ?_⟩
  · intro d
    by_cases h : r.before.2.1 = true
    · simp [controlEpoch, h, source]
    · have hf : r.before.2.1 = false := Bool.eq_false_iff.mpr h
      simp [controlEpoch, hf, h]
  · intro d a ha
    by_cases h : r.before.2.1 = true ∧ d = source
    · have eq : a = act := by simpa [h] using ha.symm
      subst a
      rcases h with ⟨old, hd⟩
      subst d
      by_cases hn : next.2.1 = true
      · simp only [act, hn, if_pos, Authorized]
        refine ⟨⟨target, by simp⟩, ?_, ?_⟩
        · refine ⟨r, recorded, rfl, rfl, next.2.2, control_owner_allowed _ _ _, ?_⟩
          intro d; simp [target]
        · intro d hd
          have eq : d = target := by simpa using hd
          subst d
          constructor
          · simp [controlEpoch, next, hn, target]
          · rfl
      · have hf : next.2.1 = false := Bool.eq_false_iff.mpr hn
        simp only [act, hn, if_neg, Authorized]
        refine ⟨r, recorded, rfl, rfl, rfl, ?_⟩
        exact control_drop_requires_close r.generation r.before r.event old hf
    · simp [h] at ha

/-- A finite trace can be arbitrarily long. Its records and complete lineage are
    external to the 16-state control representation. -/
inductive ControlTrace (records : List ControlRecord) : Nat → Control → Nat → Control → Type where
  | done {g s} : ControlTrace records g s g s
  | next {g s last final} (a : ControlEvent)
      (recorded : ControlRecord.mk g s a ∈ records)
      (tail : ControlTrace records (g+1) (controlStep s a) last final) :
      ControlTrace records g s last final

def ControlTrace.toHistory {records : List ControlRecord} {g last : Nat} {s final : Control} :
    ControlTrace records g s last final →
      History (controlArchivePolicy records) (controlEpoch g s) (controlEpoch last final)
  | .done => .done
  | .next a recorded tail => .next (controlLineageStep records ⟨_,_,a⟩ recorded) tail.toHistory

theorem control_trace_preserves_duty {records : List ControlRecord} {g last : Nat} {s final : Control}
    (trace : ControlTrace records g s last final) (opened : s.2.1 = true) :
    ∃ endpoint, Follows trace.toHistory (.openDuty (controlDuty g s.2.2)) endpoint ∧
      Sound (controlArchivePolicy records) (controlEpoch last final) endpoint := by
  apply history_has_endpoint trace.toHistory
  simp [Sound, controlEpoch, opened]

/-- A non-PASS at the resulting boundary always enrolls a review obligation. -/
theorem control_nonpass_latched (s : Control) (a : ControlEvent)
    (bad : controlVerdict (controlStep s a) ≠ .pass) :
    (controlStep s a).2.1 = true := by
  rcases s with ⟨⟨d,e⟩,⟨l,o⟩⟩
  cases d <;> cases e <;> cases l <;> cases o <;> cases a with
  | withdrawDirect => first | contradiction | decide
  | withdrawAlternative => first | contradiction | decide
  | restoreDirect => first | contradiction | decide
  | restoreAlternative => first | contradiction | decide
  | closeAt authorized owner =>
    cases authorized <;> cases owner <;> first | contradiction | decide
  | handoff authorized owner =>
    cases authorized <;> cases owner <;> first | contradiction | decide

/-- Numerical generation and responsibility preservation refer to the exact
    same finite control transition and its complete archived suffix. -/
theorem control_generated_lifecycle {records : List ControlRecord} {g last : Nat}
    (s : Control) (a : ControlEvent) {final : Control}
    (tail : ControlTrace records (g+1) (controlStep s a) last final) :
    (controlVerdict (controlStep s a) = .pass →
      ∀ w ∈ controlWorlds, possible inputEvidence (controlLive (controlStep s a)) w = true →
        cyberClaim 0 w) ∧
    (controlVerdict (controlStep s a) ≠ .pass →
      ∃ endpoint, Follows tail.toHistory
        (.openDuty (controlDuty (g+1) (controlStep s a).2.2)) endpoint ∧
        Sound (controlArchivePolicy records) (controlEpoch last final) endpoint) := by
  constructor
  · intro good; exact control_pass_sound (controlStep s a) good
  · intro bad
    exact control_trace_preserves_duty tail (control_nonpass_latched s a bad)

private def ControlTrace.weaken {records larger : List ControlRecord}
    {g last : Nat} {s final : Control}
    (h : ∀ r ∈ records, r ∈ larger) :
    ControlTrace records g s last final → ControlTrace larger g s last final
  | .done => .done
  | .next a recorded tail => .next a (h _ recorded) (tail.weaken h)

def controlFinal (s : Control) : List ControlEvent → Control
  | [] => s
  | a :: rest => controlFinal (controlStep s a) rest

def controlRecords (g : Nat) (s : Control) : List ControlEvent → List ControlRecord
  | [] => []
  | a :: rest => ⟨g,s,a⟩ :: controlRecords (g+1) (controlStep s a) rest

/-- Construct a checked, nonempty archived trace from actual control events;
    the event list is not assumed to possess a valid lineage. -/
def controlTraceOfEvents (g : Nat) (s : Control) (events : List ControlEvent) :
    ControlTrace (controlRecords g s events) g s (g+events.length) (controlFinal s events) := by
  cases events with
  | nil => exact .done
  | cons a rest =>
    have tail := controlTraceOfEvents (g+1) (controlStep s a) rest
    have tail' := tail.weaken (larger := controlRecords g s (a::rest)) (by
      intro r hr; exact List.mem_cons_of_mem _ hr)
    have trace := ControlTrace.next a (by simp [controlRecords]) tail'
    simpa [controlFinal, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using trace
termination_by events.length

def controlScenario : List ControlEvent :=
  [.withdrawDirect, .withdrawAlternative, .handoff true true,
    .restoreDirect, .closeAt false true, .closeAt true false, .closeAt true true]

def controlScenarioTrace :
    ControlTrace (controlRecords 0 ((true,true),(false,false)) controlScenario)
      0 ((true,true),(false,false)) 7 ((true,false),(false,true)) :=
  controlTraceOfEvents 0 ((true,true),(false,false)) controlScenario

example : controlVerdict (controlFinal ((true,true),(false,false)) controlScenario) = .pass ∧
    (controlFinal ((true,true),(false,false)) controlScenario).2 = (false,true) := by decide

/-- One finite implementation realizes the concrete numerical decision and its
    generated/retained obligations over every recorded finite control trace.
    The answer is read from the implementation's updated code, not directly
    assumed from the reference semantics. -/
theorem beacon_finite_lifecycle_realization :
    ∃ n, ∃ implementation : Realizer controlMachine controlReport n,
      TotalReports controlReport ∧
      ∀ (records : List ControlRecord) (g last : Nat) (s : Control) (a : ControlEvent)
        (final : Control) (recorded : ControlRecord.mk g s a ∈ records)
        (tail : ControlTrace records (g+1) (controlStep s a) last final),
      let answer := implementation.output (implementation.update (implementation.encode (s,g)) a)
      (answer.1 = .pass →
        ∀ w ∈ controlWorlds, possible inputEvidence (controlLive (controlStep s a)) w = true →
          cyberClaim 0 w) ∧
      (answer.1 ≠ .pass →
        ∃ endpoint, Follows tail.toHistory
          (.openDuty (controlDuty (g+1) (controlStep s a).2.2)) endpoint ∧
          Sound (controlArchivePolicy records) (controlEpoch last final) endpoint) ∧
      (s.2.1 = true →
        ∃ endpoint, Follows (ControlTrace.next a recorded tail).toHistory
          (.openDuty (controlDuty g s.2.2)) endpoint ∧
          Sound (controlArchivePolicy records) (controlEpoch last final) endpoint) := by
  obtain ⟨n, ⟨implementation⟩⟩ := beacon_control_finite_realizer.1
  refine ⟨n, implementation, beacon_control_finite_realizer.2, ?_⟩
  intro records g last s a final recorded tail
  have exactOutput :
      implementation.output (implementation.update (implementation.encode (s,g)) a) =
        (controlVerdict (controlStep s a), (controlStep s a).2.1, (controlStep s a).2.2) := by
    rw [implementation.update_ok, implementation.output_ok]
    rfl
  dsimp only
  rw [exactOutput]
  have result := control_generated_lifecycle s a tail
  exact ⟨result.1, result.2, control_trace_preserves_duty (ControlTrace.next a recorded tail)⟩


/-- A distinct declared assurance rule, on the same actual dynamics. -/
def cyberZeroGood {n : Nat} (t : Nat) (w : CyberWorld n) : Bool := decide (w.c t = 0)

def cyberZeroClaim {n : Nat} (t : Nat) (w : CyberWorld n) : Prop :=
  ∀ i ∈ List.range 2, 2*mag (w.x (t+1) i) ≤ w.d

theorem cyber_zero_bridge {n : Nat} (t : Nat) (ht : t < n) (w : CyberWorld n) :
    cyberZeroGood t w = true ↔ cyberZeroClaim t w := by
  have h := beacon_cyber_zero_window_exact w.M w.x w.c w.d n w.positive
    w.boxes w.initial w.bits w.step t ht
  simpa [cyberZeroGood, cyberZeroClaim] using h.symm

/-- Changing the threshold can change the actual proposition and the evidence
    verdict, despite unchanged dynamics, observations, and judgment origin. -/
theorem rule_change_requires_recheck :
    cyberClaim 0 (oneStepWorld 1 (by decide)) ∧
    ¬ cyberZeroClaim 0 (oneStepWorld 1 (by decide)) ∧
    review controlWorlds inputEvidence (cyberGood 0) [false] = .pass ∧
    review controlWorlds inputEvidence (cyberZeroGood 0) [false] = .hold := by
  refine ⟨(cyber_bridge 0 (by decide) _).mp (by decide), ?_, by decide, by decide⟩
  intro h
  have impossible := (cyber_zero_bridge 0 (by decide) _).mpr h
  change false = true at impossible
  contradiction

private def broadBinding : Binding :=
  ⟨"fixed-origin", "same-system", "same-action", "owner-A", "Beacon-boxes-v1",
    "integer-grid-v1", "cyber-threshold-3d/2", 0⟩

private def strictBinding : Binding :=
  { broadBinding with rule := "cyber-threshold-d/2", generation := 1 }

/-- The receiver's new scope and new rule are supplied independently of the old
    packet. That packet cannot authorize the changed boundary. -/
theorem old_rule_packet_rejected :
    verify controlWorlds inputEvidence (cyberZeroGood 0)
      (⟨strictBinding, [false]⟩ : Snapshot Bool)
      (issue controlWorlds inputEvidence (cyberGood 0) ⟨broadBinding, [false]⟩) = false := by
  decide

/-- A true numerical judgment cannot replace even one missing credential kind. -/
theorem missing_credential_blocks (v : Verdict) (e : Epoch) (g : GateRecords)
    (kind : CredentialKind)
    (missing : ¬ ∃ c ∈ g.records, c.kind = kind ∧ c.binding = g.binding ∧
      c.live = true ∧ c.trusted = true ∧ c.asserted = true) :
    ¬ finalizable v e g := by
  intro h
  exact missing (h.2.2 kind)

/-- A restored proof cannot finalize a boundary while an earlier duty is open. -/
theorem unresolved_duty_blocks (v : Verdict) (e : Epoch) (g : GateRecords)
    (d : Duty) (opened : d ∈ e.duties) : ¬ finalizable v e g := by
  intro h
  rw [h.2.1] at opened
  contradiction

end Lifecycle

/-! ## 5. Nonvacuity and explicit separation examples -/

section Examples

-- Complete finite evidence semantics: direct support OR (past AND bridge).
-- Worlds: 0 safe; 1 bad excluded by direct or past; 2 bad excluded by direct or bridge.
def fixtureAccept (e w : Nat) : Bool :=
  if w = 0 then true else if e = 0 then false else if e = 1 then decide (w ≠ 1) else decide (w ≠ 2)

def fixtureGood (w : Nat) : Bool := w == 0

example : review [0,1,2] fixtureAccept fixtureGood [0,1,2] = .pass := by decide
example : review [0,1,2] fixtureAccept fixtureGood [1,2] = .pass := by decide
example : review [0,1,2] fixtureAccept fixtureGood [2] = .hold := by decide
example : review [0,1,2] fixtureAccept fixtureGood [] = .hold := by decide
example : review ([] : List Nat) fixtureAccept fixtureGood [0] = .inconsistent := by decide
example : review [1] fixtureAccept fixtureGood [] = .fail := by decide

-- Different latent records can have the same current answer but different answers after withdrawal.
def latentMachine : Semantics (Bool × Bool) Bool Bool :=
  ⟨fun s a => (s.1, a), fun s => !s.2 || s.1⟩

def latentReport (s : Bool × Bool) (o : Bool) : Prop := latentMachine.output s = o

theorem current_answer_insufficient :
    ¬ ∃ n, Nonempty (Realizer latentMachine latentReport n) := by
  apply ambiguous_report_impossible (m := latentMachine) (report := latentReport) (false, false) (true, false) true
  · rfl
  · rfl
  · intro h
    have different := congrFun h [true]
    change false = true at different
    contradiction

-- A nontrivial finite realization exists when the hidden record is retained.
-- Unbounded nuisance history is irrelevant to all specified future outputs.
def expandedMachine : Semantics ((Bool × Bool) × Nat) Bool Bool :=
  ⟨fun s a => ((s.1.1, a), s.2+1), fun s => latentMachine.output s.1⟩

def expandedReport (s : (Bool × Bool) × Nat) (o : Bool × Bool) : Prop := s.1 = o

theorem nuisance_irrelevant (s t : (Bool × Bool) × Nat) (same : s.1 = t.1) :
    FutureEq expandedMachine s t := by
  funext w
  induction w generalizing s t with
  | nil => exact congrArg latentMachine.output same
  | cons a rest ih =>
    apply ih
    change (s.1.1, a) = (t.1.1, a)
    rw [same]

-- Explicit booleans, not propositions, in the representative map.
private def rep4b (i : Fin 4) : (Bool × Bool) × Nat :=
  ((decide (i.val ≥ 2), decide (i.val % 2 = 1)), 0)

theorem finite_nuisance_realization : ∃ n, Nonempty (Realizer expandedMachine expandedReport n) := by
  apply (finite_realizer_iff expandedMachine expandedReport ((false,false),0)).mpr
  constructor
  · refine ⟨4, rep4b, ?_⟩
    rintro ⟨⟨a,b⟩,k⟩
    cases a <;> cases b
    · exact ⟨0, nuisance_irrelevant _ _ (by rfl)⟩
    · exact ⟨1, nuisance_irrelevant _ _ (by rfl)⟩
    · exact ⟨2, nuisance_irrelevant _ _ (by rfl)⟩
    · exact ⟨3, nuisance_irrelevant _ _ (by rfl)⟩
  · intro s t o hs ht
    exact nuisance_irrelevant s t (hs.trans ht.symm)
private theorem finiteNatBound (n : Nat) (f : Fin n → Nat) :
    ∃ b, ∀ i, f i < b := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih (fun i => f i.succ)
    refine ⟨max (f 0 + 1) b, ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · have h := Nat.le_max_left (f 0 + 1) b
      omega
    · intro j
      have h := Nat.le_max_right (f 0 + 1) b
      have hj := hb j
      omega

/-- An arbitrarily large archive key can be queried later, even though each answer
    is only Boolean. Such future obligations cannot have exact finite memory. -/
def archiveQueryMachine : Semantics (Nat × Bool) Nat Bool :=
  ⟨fun s key => (s.1, decide (s.1 = key)), fun s => s.2⟩

theorem archiveQuery_infinite_index : ¬ FiniteIndex archiveQueryMachine := by
  rintro ⟨n, rep, cover⟩
  obtain ⟨b, hb⟩ := finiteNatBound n (fun i => (rep i).1)
  obtain ⟨i, hi⟩ := cover (b, false)
  have distinct : (rep i).1 ≠ b := by have h := hb i; omega
  have eq := congrFun hi [b]
  simp [profile, run, archiveQueryMachine, distinct] at eq

/-- An origin can be irrelevant to a current answer but essential for a permitted
    later question. Omitting it from reports destroys exact realizability. -/
def originQueryMachine : Semantics (Bool × Bool) Unit Bool :=
  ⟨fun s _ => (s.1, s.1), fun s => s.2⟩

def originBlindReport (s : Bool × Bool) (o : Bool) : Prop := s.2 = o

theorem origin_distinct_profiles :
    ¬ FutureEq originQueryMachine (false, false) (true, false) := by
  intro h
  have eq := congrFun h [()]
  change false = true at eq
  contradiction

/-- Exact finite storage fails even though each individual query has two answers. -/
theorem archive_no_finite_realizer {O : Type} (report : (Nat × Bool) → O → Prop) :
    ¬ ∃ n, Nonempty (Realizer archiveQueryMachine report n) := by
  intro h
  exact archiveQuery_infinite_index ((finite_realizer_iff archiveQueryMachine report (0,false)).mp h).1

/-- A present-only report omitting a future-relevant origin is insufficient. -/
theorem origin_blind_impossible :
    ¬ ∃ n, Nonempty (Realizer originQueryMachine originBlindReport n) :=
  ambiguous_report_impossible (false,false) (true,false) false rfl rfl origin_distinct_profiles


end Examples

end BeaconFiniteClosure

#print axioms BeaconFiniteClosure.finite_realizer_iff
#print axioms BeaconFiniteClosure.observable_finite_realizer_iff
#print axioms BeaconFiniteClosure.beacon_window_bound
#print axioms BeaconFiniteClosure.beacon_cyber_window_exact
#print axioms BeaconFiniteClosure.evidence_hits_iff
#print axioms BeaconFiniteClosure.withdrawal_semantics_iff
#print axioms BeaconFiniteClosure.Lifecycle.beacon_lifecycle
#print axioms BeaconFiniteClosure.Lifecycle.receive_beacon
#print axioms BeaconFiniteClosure.Lifecycle.run_old_duty
#print axioms BeaconFiniteClosure.Lifecycle.run_new_duty
#print axioms BeaconFiniteClosure.Lifecycle.beacon_control_finite_realizer
#print axioms BeaconFiniteClosure.Lifecycle.control_pass_sound
#print axioms BeaconFiniteClosure.Lifecycle.stale_rejected
#print axioms BeaconFiniteClosure.current_answer_insufficient
#print axioms BeaconFiniteClosure.finite_nuisance_realization

#print axioms BeaconFiniteClosure.beacon_cyber_zero_window_exact
#print axioms BeaconFiniteClosure.finite_support_representation
#print axioms BeaconFiniteClosure.support_semantics_iff
#print axioms BeaconFiniteClosure.four_verdicts_from_supports
#print axioms BeaconFiniteClosure.Lifecycle.dutyFor_injective
#print axioms BeaconFiniteClosure.Lifecycle.control_realizer_constructive
#print axioms BeaconFiniteClosure.Lifecycle.control_realizer_pass_sound
#print axioms BeaconFiniteClosure.Lifecycle.controlLineageStep
#print axioms BeaconFiniteClosure.Lifecycle.control_generated_lifecycle
#print axioms BeaconFiniteClosure.Lifecycle.controlScenarioTrace
#print axioms BeaconFiniteClosure.archive_no_finite_realizer
#print axioms BeaconFiniteClosure.origin_blind_impossible

#print axioms BeaconFiniteClosure.Lifecycle.beacon_finite_lifecycle_realization

#print axioms BeaconFiniteClosure.Lifecycle.rule_change_requires_recheck
#print axioms BeaconFiniteClosure.Lifecycle.old_rule_packet_rejected
#print axioms BeaconFiniteClosure.Lifecycle.missing_credential_blocks
#print axioms BeaconFiniteClosure.Lifecycle.unresolved_duty_blocks

#print axioms BeaconFiniteClosure.Lifecycle.run_guarantee_responsibility
