module

public import Damping.LocalLift
public import Damping.RegularityStrain

@[expose] public section

/-!
# Strong displacement derivatives including the spectral kernel

A measurable multiplier bounded by the square root of one plus frequency
takes the displacement derivative into L² continuously. In particular,
the unweighted displacement is differentiable as an L²-valued function.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J : Set ℝ} {a : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

namespace IsSolution

/-- Continuity in the graph norm implies norm continuity of any measured
additive observation with a uniform bound by the graph density. -/
theorem continuous_observation (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (Q : Y → E → E → E) (hQ : ∀ t ∈ J,
      AEStronglyMeasurable (fun y => Q y (u t y) (v t y)) ν)
    (hsub : ∀ y x z x' z', Q y x z - Q y x' z' = Q y (x - x') (z - z'))
    {K : ℝ} (hbound : ∀ y x z, ‖Q y x z‖ ^ 2 ≤ K * (‖x‖ ^ 2 + density (ω y) x z)) :
    ∃ U : ℝ → Lp E 2 ν, (∀ t ∈ J, ⇑(U t) =ᵐ[ν] (fun y => Q y (u t y) (v t y))) ∧
      ContinuousOn U J := by
  classical
  let q := fun t y => Q y (u t y) (v t y)
  have hm (t : ℝ) (ht : t ∈ J) : MemLp (q t) 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm (hQ t ht)).mpr
    have hi := ((h.domain t ht).disp.add (h.domain t ht).weighted).const_mul K
    refine hi.mono' ((hQ t ht).norm.pow 2) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound _ _ _
  let U := fun t => if ht : t ∈ J then (hm t ht).toLp (q t) else 0
  have hU (t : ℝ) (ht : t ∈ J) : ⇑(U t) =ᵐ[ν] q t := by
    rw [show U t = (hm t ht).toLp (q t) from dite_eq_left ht]
    exact MemLp.coeFn_toLp _
  refine ⟨U, hU, ?_⟩
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  let B := fun r => K * ∫ y, (‖u r y - u t y‖ ^ 2 +
       density (ω y) (u r y - u t y) (v r y - v t y)) ∂ν
  have hB : Tendsto B (𝓝[J] t) (𝓝 0) := by
    simpa only [mul_zero] using (h.cont t ht).const_mul K
  have hBs : Tendsto (fun r => Real.sqrt (B r)) (𝓝[J] t) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hB.sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hBs
  filter_upwards [self_mem_nhdsWithin] with r hr
  apply Real.le_sqrt_of_sq_le
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  unfold B
  rw [← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _)
    ((Regularity.integrable_graph_diff (h.domain r hr) (h.domain t ht) hω hmω).const_mul K)
  filter_upwards [hU r hr, hU t ht, Lp.coeFn_sub (U r) (U t)] with y h1 h2 h3
  simp only [real_inner_self_eq_norm_sq, h3, Pi.sub_apply, h1, h2, q, hsub]
  exact hbound _ _ _

/-- A velocity multiplier can grow as the square root of the frequency. -/
theorem continuous_velocity (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    {p : Y → ℝ} (hp : Measurable p) {B : ℝ} (hB : 0 ≤ B)
    (hpB : ∀ y, p y ^ 2 ≤ B * (1 + ω y)) :
    ∃ V : ℝ → Lp E 2 ν, (∀ t ∈ J, ⇑(V t) =ᵐ[ν] (fun y => p y • v t y)) ∧ ContinuousOn V J := by
  refine h.continuous_observation hω hmω (fun y _ z => p y • z)
    (fun t ht => hp.aestronglyMeasurable.smul (h.domain t ht).measV)
    (fun _ _ _ _ _ => (smul_sub _ _ _).symm) (K := B) ?_
  intro y x z
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hy := hω y
  calc
    _ ≤ B * (1 + ω y) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (hpB y) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB
      apply le_add_of_nonneg_of_le (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- Strong differentiation after any measurable multiplier with
squared modulus bounded by one plus frequency. Taking sqrt(1+ω)
gives the graph norm for the quarter-power domain. -/
theorem displacement_derivative_weighted (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) {p : Y → ℝ}
    (hp : Measurable p) (hpB : ∀ y, p y ^ 2 ≤ 1 + ω y) :
    ∃ U V : ℝ → Lp E 2 ν,
      (∀ t ∈ J, ⇑(U t) =ᵐ[ν] (fun y => p y • u t y) ∧
        ⇑(V t) =ᵐ[ν] (fun y => p y • v t y)) ∧
      ContinuousOn U J ∧ ContinuousOn V J ∧
      (∀ t ∈ J, HasDerivWithinAt U (V t) J t) := by
  have hbu (y : Y) (x z : E) :
      ‖p y • x‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + density (ω y) x z) := by
    have hy := hω y
    have hx : ‖ω y • x‖ ^ 2 ≤ density (ω y) x z :=
      (le_add_of_nonneg_right (sq_nonneg ‖z‖)).trans
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hy))
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hx ⊢
    have himp : p y ^ 2 ≤ 2 * (1 + ω y ^ 2) := by
      nlinarith only [hpB y, sq_nonneg (ω y - 1), sq_nonneg (ω y)]
    linarith only [mul_le_mul_of_nonneg_right himp (sq_nonneg ‖x‖), hx]
  obtain ⟨U, hU, hcU⟩ := h.continuous_observation hω hmω (fun y x _ => p y • x)
    (fun t ht => hp.aestronglyMeasurable.smul (h.domain t ht).measU)
    (fun _ _ _ _ _ => (smul_sub _ _ _).symm) hbu
  obtain ⟨V, hV, hcV⟩ := h.continuous_velocity hω hmω hp zero_le_one
    (fun y => by simpa only [one_mul] using hpB y)
  refine ⟨U, V, fun t ht => ⟨hU t ht, hV t ht⟩, hcU, hcV,
    Lift.hasDerivWithinAt_L2 hJ hU hV hcV ?_ ?_⟩
  · filter_upwards [h.modes] with y hy
    exact fun t ht => (hy.du t ht).const_smul (p y)
  · filter_upwards [h.modes] with y hy
    exact continuousOn_const.smul (HasDerivWithinAt.continuousOn hy.dv)

/-- A spectral solution is strongly differentiable in the original Hilbert
space, without any lower bound on frequency. -/
theorem displacement_derivative (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) :
    ∃ U V : ℝ → Lp E 2 ν,
      (∀ t ∈ J, ⇑(U t) =ᵐ[ν] u t ∧ ⇑(V t) =ᵐ[ν] v t) ∧
      ContinuousOn U J ∧ ContinuousOn V J ∧
      (∀ t ∈ J, HasDerivWithinAt U (V t) J t) := by
  simpa only [one_smul] using h.displacement_derivative_weighted hJ hω hmω
    (p := fun _ => 1) measurable_const
    (fun y => by rw [one_pow]; exact le_add_of_nonneg_right (hω y))

end IsSolution
end Damping.Local
