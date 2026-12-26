module

public import Kirchhoff.Slow.Discretize
public import Kirchhoff.Slow.Itinerary
public import Kirchhoff.Slow.Matching

@[expose] public section

/-!
# The rounded pendulum schedule

The slow variables here are `u = θ - π/2` and `s = -ℓ`. A different number
of elementary returns may realize a high and a low word. Each component of the
schedule uses the actual pendulum flow and its actual Fréchet derivative.
-/

noncomputable section

namespace Kirchhoff.Slow.Estimate

open Set Filter
open Kirchhoff.Itinerary
open Discretize Increments Pendulum Schedule

abbrev Point := ℝ × ℝ

/-- One bound for the two field derivatives and the speed on orbits issued
from the ball of radius `R`. -/
def fieldCost (α K R : ℝ) :=
  max (max |α| |α * K ^ 2|) (max (2 * |α * K ^ 2|) (max (|α| * (R + |K|)) |α * K ^ 2|))

theorem fieldCost_nonneg (α K R : ℝ) : 0 ≤ fieldCost α K R :=
  (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem field_bounds (α K R : ℝ) :
    Bounds (field α K) (fieldCost α K R) (fieldCost α K R) := by
  have hd : Differentiable ℝ (field α K) :=
    (contDiff_field.differentiable (by simp)).comp
      ((differentiable_const (c := (α,K))).prodMk differentiable_id)
  exact (Bounds.mk hd (field_deriv_bound α K) (field_deriv_lip α K)).weaken
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))

theorem field_speed (α K R : ℝ) {x : Point} (hx : ‖x‖ ≤ R) (t : ℝ) :
    ‖field α K (flow α K t x)‖ ≤ fieldCost α K R :=
  (field_flow_bound α K R hx t).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem flow_radius (α K R : ℝ) {x : Point} (hx : ‖x‖ ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    ‖flow α K t x‖ ≤ R + fieldCost α K R * t := by
  have h := curve_displacement (fun s _ => flow_derivative α K x s)
    (fun s _ => field_speed α K R hx s) (a := 0) le_rfl ht le_rfl
  rw [flow_zero, sub_zero] at h
  exact (norm_le_norm_sub_add _ x).trans ((add_le_add h hx).trans_eq (add_comm _ _))

theorem flow_differential (α K : ℝ) (x v : Point) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (flow α K s) x v)
      (fderiv ℝ (field α K) (flow α K t x) (fderiv ℝ (flow α K t) x v)) t :=
  SmoothFlow.hasDerivAt_variation
    (F := fun p : ℝ × ℝ => field p.1 p.2)
    (Φ := fun (p : ℝ × ℝ) y s => flow p.1 p.2 s y)
    contDiff_field (fun p => flow_zero p.1 p.2)
    (fun p => flow_derivative p.1 p.2) (fun p => flow_add p.1 p.2) (α,K) x v t

/-- A common constant for value error, differential error, derivative norm,
and variation of the differential, independent of the number of copies. -/
def stayBound (M T γ : ℝ) :=
  max (stayCost M T γ) (max (Real.exp (180 * M * T))
    (T * wordVariation M * Real.exp (180 * M * T) ^ 2))

/-- The two finite tails together dominate the error from switches wherever
they lie relative to the ends of this stay. -/
def envelope (γ : ℝ) (n i : ℕ) := γ ^ i + γ ^ (n-1-i)


section Single

variable {α K R T γ ε M : ℝ} {x : Point} {m : ℕ} {B : ℕ → ℕ → Point → Point}

/-- Data to check at the elementary hits of one stay. The two sums use a
common slow input at the start of each complete word. -/
def WordData (α K T γ ε M : ℝ) (B : ℕ → ℕ → Point → Point) (m : ℕ) (x : Point) : Prop :=
  ∀ i < ⌊T / ε⌋₊, ArcBounds (B i) m M ∧
    FrozenAt ε (envelope γ ⌊T / ε⌋₊ i) M (B i) m (field α K) (flow α K (i * ε) x)

theorem single (he : 0 < ε) (he' : ε ≤ 1) (hM : fieldCost α K R ≤ M)
    (hs : 180 * ε * M ≤ 1) (ht : 0 ≤ T) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hm : m ≤ 90) (hx : ‖x‖ ≤ R) (hb : WordData α K T γ ε M B m x) :
    Approx (run ε B m ⌊T / ε⌋₊) (flow α K T) x ε (stayBound M T γ) := by
  have hM₀ := (fieldCost_nonneg α K R).trans hM
  have hV := (field_bounds α K R).weaken hM hM
  have h₀ := stay_c1 (V := field α K) (φ := flow α K) (x := x)
    (δ := envelope γ ⌊T / ε⌋₊) he he' hM₀ hs ht rfl hγ hγ' hm
    (fun i _ => ⟨add_nonneg (pow_nonneg hγ i) (pow_nonneg hγ _), le_rfl⟩)
    (B := B) (fun i hi => (hb i hi).1) (fun i hi => (hb i hi).2)
    hV (funext (flow_zero α K)) (fun t _ => flow_derivative α K x t)
    (fun v t _ => flow_differential α K x v t) (fun t _ => (field_speed α K R hx t).trans hM)
  have h₁ : stayCost M T γ * ε ≤ stayBound M T γ * ε :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) he.le
  refine ⟨?_, (contDiff_flow α K T).differentiable (by simp), h₀.1.trans h₁,
    h₀.2.trans h₁⟩
  have h₂ := uniform_bounds (F := fun i => word ε (B i) m)
    (L := 180*M) (H := wordVariation M)
    (by positivity) (by unfold wordVariation; positivity) he.le (rounding ht he).1
    (fun i hi => word_bounds (hb i hi).1 hm he.le he' hM₀ hs)
  exact h₂.weaken ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

end Single


section Lists

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- True selects a high stay. -/
def params (α L β H : ℝ) (b : Bool) : Point := if b then (β,H) else (α,L)

def move (A : Bool → Point) (t : Stay) := flow (A t.1).1 (A t.1).2 t.2

/-- The exact endpoint map of a finite list of stays, in chronological order. -/
def target (A : Bool → Point) : List Stay → Point → Point
  | [] => id
  | t :: q => target A q ∘ move A t

/-- Radius needed at the beginning of the following stay. -/
def radius (A : Bool → Point) (R : ℝ) (t : Stay) :=
  R + fieldCost (A t.1).1 (A t.1).2 R * t.2

/-- Select these constants before discretization. -/
def threshold (A : Bool → Point) : ℝ → List Stay → ℝ
  | _, [] => 0
  | R, t :: q => max (fieldCost (A t.1).1 (A t.1).2 R) (threshold A (radius A R t) q)

def price (M γ : ℝ) : List Stay → ℝ
  | [] => 1
  | t :: q => joinCost (stayBound M t.2 γ) (price M γ q)

/-- Only elementary derivatives and frozen increments are tested here.
Neither the approximating endpoint nor its derivative is tested. -/
def Checks (A : Bool → Point) (W : Bool → Word) (γ ε M : ℝ) (B : ℕ → Z × Point → Point) :
    ℕ → List Stay → Point → Prop
  | _, [], _ => True
  | a, t :: q, x =>
    WordData (A t.1).1 (A t.1).2 t.2 γ ε M
      (Discretize.chunk B a (W t.1).hits) (W t.1).hits x ∧
    Checks A W γ ε M B (a + ⌊t.2 / ε⌋₊ * (W t.1).hits) q (move A t x)

variable {A : Bool → Point} {W : Bool → Word} {γ ε M R : ℝ} {B : ℕ → Z × Point → Point}
  {a : ℕ} {q : List Stay} {x : Point}

omit [NormedSpace ℝ Z] in
/-- The changes of field and all rounding errors have a common bound across
the entire list. The coefficient depends only on the selected durations,
the geometric decay and the elementary estimates. -/
theorem list_c1 (he : 0 < ε) (he' : ε ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hs : 180 * ε * M ≤ 1) (ht : ∀ t ∈ q, 0 ≤ t.2) (hM : threshold A R q ≤ M)
    (hx : ‖x‖ ≤ R) (hb : Checks A W γ ε M B a q x) :
    Approx (slice ε B a (hits W ε q)) (target A q) x ε (price M γ q) := by
  induction q generalizing a x R with
  | nil => exact approx_id x he.le
  | cons t q ih =>
    rw [threshold, max_le_iff] at hM
    rw [Checks] at hb
    have ht₀ := ht t (List.mem_cons_self ..)
    have hm : (W t.1).hits ≤ 90 := by cases W t.1 <;> simp
    have hfirst := single he he' hM.1 hs ht₀ hγ hγ' hm hx hb.1
    have hnext : ‖move A t x‖ ≤ radius A R t := flow_radius _ _ _ hx ht₀
    have htail := ih (fun s hs' => ht s (List.mem_cons_of_mem _ hs')) hM.2 hnext hb.2
    rw [hits_cons, slice_split, slice_run]
    exact hfirst.comp htail he.le he'

/-- Applying the actual elementary recurrence agrees with ordered composition
of the words, including those inside a ninety-hit stay. -/
theorem advances_c1 (he : 0 < ε) (he' : ε ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hs : 180 * ε * M ≤ 1) (ht : ∀ t ∈ q, 0 ≤ t.2) (hM : threshold A R q ≤ M)
    (hx : ‖x‖ ≤ R) (hb : Checks A W γ ε M B 0 q x) :
    Approx (fun y => slow ε B (hits W ε q) (0,y)) (target A q) x ε (price M γ q) := by
  rw [← slice_origin]
  exact list_c1 he he' hγ hγ' hs ht hM hx hb

end Lists


section Prefixes

variable {Z : Type*} [NormedAddCommGroup Z]
  {A : Bool → Point} {W : Bool → Word} {γ ε M : ℝ} {B : ℕ → Z × Point → Point}
  {a : ℕ} {q : List Stay} {x : Point}

/-- Splitting at a particular stay gives its exact offset in hits and its
reference initial value. -/
theorem checks_iff :
    Checks A W γ ε M B a q x ↔
      ∀ l t r, q = l ++ t :: r →
        WordData (A t.1).1 (A t.1).2 t.2 γ ε M
          (Discretize.chunk B (a + hits W ε l) (W t.1).hits) (W t.1).hits (target A l x) := by
  induction q generalizing a x with
  | nil =>
    constructor
    · intro _ l t r h
      cases l <;> simp at h
    · intro _
      exact True.intro
  | cons s q ih =>
    rw [Checks, ih]
    constructor
    · rintro ⟨hf,ht⟩ l t r h
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa only [hits_nil, Nat.add_zero, target, id_eq] using hf
      | cons s' l =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl,h⟩ := h
        rw [hits_cons, target, Function.comp_apply, ← Nat.add_assoc]
        exact ht l t r h
    · intro h
      constructor
      · simpa only [hits_nil, Nat.add_zero, target, id_eq] using h [] s q rfl
      · intro l t r hl
        have h' := h (s :: l) t r (by rw [hl, List.cons_append])
        rw [hits_cons, target, Function.comp_apply, ← Nat.add_assoc] at h'
        exact h'

end Prefixes


section Range

/-- A bound for every intermediate reference state, obtained before choosing
the cutoff or the elementary estimates. -/
def endRadius (A : Bool → Point) : ℝ → List Stay → ℝ
  | R, [] => R
  | R, t :: q => endRadius A (radius A R t) q

variable {A : Bool → Point} {R : ℝ} {q l r : List Stay} {t : Stay} {x : Point}

theorem le_endRadius (A : Bool → Point) (R : ℝ) (hq : Positive q) :
    R ≤ endRadius A R q := by
  induction q generalizing R with
  | nil => exact le_rfl
  | cons t q ih =>
    have hm : R ≤ radius A R t := le_add_of_nonneg_right
      (mul_nonneg (fieldCost_nonneg _ _ _) (hq t (List.mem_cons_self ..)).le)
    exact hm.trans (ih _ (fun s hs => hq s (List.mem_cons_of_mem _ hs)))

theorem estimate_range (A : Bool → Point) (hq : Positive q) (hs : q = l ++ t :: r)
    (hx : ‖x‖ ≤ R) {s : ℝ} (ht : s ∈ Icc 0 t.2) :
    ‖flow (A t.1).1 (A t.1).2 s (target A l x)‖ ≤ endRadius A R q := by
  subst q
  induction l generalizing x R with
  | nil =>
    have htail : Positive r := fun b hb => hq b (List.mem_cons_of_mem _ hb)
    have h : ‖flow (A t.1).1 (A t.1).2 s x‖ ≤ radius A R t :=
      (flow_radius _ _ _ hx ht.1).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ht.2 (fieldCost_nonneg _ _ _)))
    exact h.trans (le_endRadius A (radius A R t) htail)
  | cons b l ih =>
    have h₀ := (hq b (List.mem_cons_self ..)).le
    have htail : Positive (l ++ t :: r) := fun c hc => hq c (List.mem_cons_of_mem _ hc)
    exact ih (flow_radius (A b.1).1 (A b.1).2 R hx h₀) htail

end Range


section Targets

/-- The list convention gives the stated order of the two quarter periods. -/
theorem target_future (α L β H : ℝ) :
    target (params α L β H) (future α L β H) = cycle α L β H := rfl

theorem target_past (α L β H : ℝ) : target (params α L β H) past = flow α L 1 := rfl

theorem target_middle (α L β H : ℝ) (p : List (ℝ × ℝ)) :
    target (params α L β H) (middle p) = schedule α L β H p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨a,b⟩ := t
    change (target (params α L β H) (middle p) ∘ flow α L b) ∘ flow β H a = _
    rw [ih]
    rfl

theorem target_stays (α L β H : ℝ) (p : List (ℝ × ℝ)) (k : ℤ) :
    target (params α L β H) (stays α L β H p k) = block α L β H p k := by
  unfold stays block
  split
  · exact target_past _ _ _ _
  · split
    · exact target_middle _ _ _ _ _
    · exact target_future _ _ _ _

end Targets


section Bridge

open Matching

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Matching.System Z Point} {D H₀ : ℝ}

/-- The norm of the coordinate evaluation is independent of the number of hits. -/
def retrieve (i : ℤ) : Matching.Path Z × Point →L[ℝ] Z × Point :=
  (BoundedContinuousFunction.evalCLM ℝ i).prodMap (ContinuousLinearMap.id ℝ Point)

theorem retrieve_bounds (i : ℤ) : Bounds (retrieve (Z := Z) i) 1 0 := by
  apply linear_bounds
  intro p
  rw [norm_prod_le_iff, Prod.norm_def]
  exact ⟨(p.1.norm_coe_le_norm i).trans (le_max_left _ _), le_max_right _ _⟩

theorem pull_bounds (hb : ∀ i, Bounds (S.B i) D H₀) (hH : 0 ≤ H₀) (k : ℤ) (j : ℕ) :
    Bounds (S.pull k j) D H₀ := by
  let i := S.blocks.start k + j
  have h := (hb i).comp (retrieve_bounds (Z := Z) i) hH
  rw [mul_one, mul_zero, one_pow, mul_one, zero_add] at h
  exact h

end Bridge

end Kirchhoff.Slow.Estimate
