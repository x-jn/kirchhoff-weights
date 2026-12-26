module

public import Damping.ArcsUniform
public import Damping.ArcsCompare

@[expose] public section

/-!
# A common bound for the finite arc estimates

Only fixed window, energy and transversality bounds enter the
constant. The active and passive index sets, the damping function
and the individual frequencies enter only through the hypotheses.
-/

noncomputable section

namespace Damping.Arcs

open Set Filter

def motionCost (H T m ν : ℝ) :=
  (2 + ceiling H) + sectionCoeff H T m + durationLip H T m ν +
    outputLip H T m ν + originalLip H T m ν * H

def stepCost (H T ν : ℝ) :=
  (stoppedError (ceiling H) T ν + externalLip (ceiling H) T ν) * freezeFactor H T

structure Bounds (β E m H T ν a C : ℝ) : Prop where
  one : 1 ≤ C
  time : T ≤ C
  lower : a⁻¹ ≤ C
  value : ceiling H ≤ C
  derivatives : ceiling H + 2 * (ceiling H + 1) * ceiling H ≤ C
  transfer : 4 * factor (2 * ceiling H) T ≤ C
  increment : 4 * (1 + 2 * ceiling H) * factor (2 * ceiling H) T * T ≤ C
  drift : (H^2 + driftFactor H) * T ≤ C
  loss : 4 * ceiling H * T ≤ C
  frozen : stepCost H T ν ≤ C
  differential : sweepCost H T ν β E m ≤ C
  motion : motionCost H T m ν ≤ C
  passive : reducedLip H T m ν ≤ C
  damping : lossLip H T m ν ≤ C

theorem bounds_large (β E m H T ν a : ℝ) :
    ∀ᶠ C in atTop, Bounds β E m H T ν a C := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop T, eventually_ge_atTop a⁻¹,
    eventually_ge_atTop (ceiling H),
    eventually_ge_atTop (ceiling H + 2 * (ceiling H + 1) * ceiling H),
    eventually_ge_atTop (4 * factor (2 * ceiling H) T),
    eventually_ge_atTop (4 * (1 + 2 * ceiling H) * factor (2 * ceiling H) T * T),
    eventually_ge_atTop ((H^2 + driftFactor H) * T),
    eventually_ge_atTop (4 * ceiling H * T),
    eventually_ge_atTop (stepCost H T ν),
    eventually_ge_atTop (sweepCost H T ν β E m),
    eventually_ge_atTop (motionCost H T m ν),
    eventually_ge_atTop (reducedLip H T m ν),
    eventually_ge_atTop (lossLip H T m ν)]
    with _ a b c d e f g h i j k l m n
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩


variable {ι : Type*}

structure Single (I B : Finset ι) (β T r C : ℝ) (ρ d : ι → ℝ)
    (x v : ι → ℝ → ℝ) (t : ℝ) : Prop where
  duration : C⁻¹ ≤ t ∧ t ≤ C
  coefficient : ∀ z ∈ Icc 0 T, β ≤ stiffness I β x z ∧ stiffness I β x z ≤ C
  first : ∀ z ∈ Icc 0 T,
    HasDerivWithinAt (stiffness I β x) (flux I ρ x v z) (Icc 0 T) z
  second : ∀ z ∈ Icc 0 T,
    HasDerivWithinAt (flux I ρ x v) (curvature I β ρ d x v z) (Icc 0 T) z
  slope : ∀ z ∈ Icc 0 T, |flux I ρ x v z| + |curvature I β ρ d x v z| ≤ C
  passive : ∀ k : ℝ, |k| ≤ 1 → 2*k^2 ≤ β → ∀ R : ℝ,
    (Rop k (curve I β T x) R t).det = 1 ∧
    ‖Rop k (curve I β T x) R t‖ ≤ C ∧
    ‖Rop k (curve I β T x) R t - 1‖ ≤ C * |R|
  transmit : ∀ j ∈ I, ∀ k : ℝ, d j = ρ j * k →
    (x j t, v j t) =
      Real.exp (-d j * t) • Rop k (curve I β T x) (ρ j) t (x j 0, v j 0)
  drift : ‖parameter I B β x v t - parameter I B β x v 0‖ ≤ C * r
  loss : 0 ≤ Arcs.loss I d v 0 t ∧ Arcs.loss I d v 0 t ≤ C * r

variable {A B : Finset ι} {β E E' m H T r ν a C τ u κ t s σ : ℝ}
  {W L ρ d η : ι → ℝ} {P Q x v y w : ι → ℝ → ℝ} {i l : A}
  {z : Kirchhoff.Modal.Mark.Chart ↥A}

variable [DecidableEq ι]


theorem Bounds.single (h : Bounds β E m H T ν a C) (ha : 0 < a) (hw : a ≤ τ-u)
    (p : Band B A β H T r W L ρ d η)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l z t s) :
    Single (B ∪ A) B β T r C ρ d x v t := by
  have hC := zero_lt_one.trans_le h.one
  have hc : C⁻¹ ≤ a := by
    simpa using (inv_le_inv₀ hC (inv_pos.mpr ha)).mpr h.lower
  have hx := q.actual
  have ht := q.hit.mem
  have hr := hx.scale
  have he := hx.loss_le ht
  refine ⟨⟨hc.trans (hw.trans q.hit.arrival.1.le),ht.2.trans h.time⟩,
    fun z hz => ⟨stiffness_ge _ _ _ _,(hx.control.upper z hz).trans h.value⟩,
    fun _ hz => hx.sol.stiffness_hasDerivWithinAt (Finset.Subset.refl _) hz,
    fun _ hz => hx.sol.flux_hasDerivWithinAt hz,
    fun _ hz => (add_le_add (hx.first hz) (hx.second hz)).trans h.derivatives, ?_,
    fun _ hj _ hk => hx.transmit hj hk ht,
    (hx.parameter_drift Finset.subset_union_left p.slow ht).trans
      (mul_le_mul_of_nonneg_right h.drift hr),
    he.1,he.2.trans (mul_le_mul_of_nonneg_right h.loss hr)⟩
  intro k hk hk₂ R
  have hh := hx.tilt hk hk₂
  have hH := hx.control.pos
  have hF := factor_nonneg (by positivity : 0 ≤ 2 * ceiling H) T
  refine ⟨Rop.det hx.continuous ht.1 R k, (hh.transfer hx.continuous ht R).trans h.transfer,
    (hh.near_identity hx.continuous ht R).trans ?_⟩
  rw [mul_right_comm _ |R| t]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans h.increment) (abs_nonneg _)

end Damping.Arcs
