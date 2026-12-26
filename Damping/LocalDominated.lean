module

public import Damping.LocalLift
public import Damping.LocalModes

@[expose] public section

/-!
# Continuous L² families from bounded-frequency modal trajectories

Uniform growth here is needed only on bounded spectral slices. The
coefficient is continuous, with no variation hypothesis.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal Topology RealInnerProductSpace

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {J : Set ℝ}

/-- The joint values of representatives at exceptional frequencies need
not be controlled. Continuity and domination are used on a single full
measure set. -/
theorem Lift.of_dominated {f : ℝ → Y → E} {B : Y → ℝ}
    (hi : Integrable B ν) (hd : ∀ᵐ y ∂ν, ∀ t ∈ J, ‖f t y‖ ^ 2 ≤ B y)
    (hm : ∀ t ∈ J, AEStronglyMeasurable (f t) ν)
    (hc : ∀ᵐ y ∂ν, ContinuousOn (fun t => f t y) J) :
    ∃ F : ℝ → Lp E 2 ν, (∀ t ∈ J, ⇑(F t) =ᵐ[ν] f t) ∧ ContinuousOn F J := by
  classical
  have hl (t : ℝ) (ht : t ∈ J) : MemLp (f t) 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm (hm t ht)).mpr
    apply hi.mono' ((hm t ht).norm.pow 2)
    filter_upwards [hd] with y hy
    change ‖‖f t y‖ ^ 2‖ ≤ B y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hy t ht
  let F := fun t => if ht : t ∈ J then (hl t ht).toLp (f t) else 0
  have hF (t : ℝ) (ht : t ∈ J) : ⇑(F t) =ᵐ[ν] f t := by
    rw [show F t = (hl t ht).toLp (f t) from dite_eq_left ht]
    exact MemLp.coeFn_toLp _
  refine ⟨F, hF, ?_⟩
  intro t ht
  let d := fun s y => ‖f s y - f t y‖ ^ 2
  have hdm : ∀ᶠ s in 𝓝[J] t, AEStronglyMeasurable (d s) ν := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((hm s hs).sub (hm t ht)).norm.pow 2
  have hdb : ∀ᶠ s in 𝓝[J] t, ∀ᵐ y ∂ν, ‖d s y‖ ≤ 4 * B y := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hd] with y hy
    unfold d
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith only [hy t ht, hy s hs, sq_nonneg (‖f s y‖ - ‖f t y‖),
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f s y) (f t y)) 2]
  have hdc : ∀ᵐ y ∂ν, Tendsto (fun s => d s y) (𝓝[J] t) (𝓝 0) := by
    filter_upwards [hc] with y hy
    simpa [d] using (((hy t ht).tendsto.sub_const (f t y)).norm.pow 2)
  have hsq : Tendsto (fun s => ∫ y, d s y ∂ν) (𝓝[J] t) (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (F := d) (f := fun _ => (0 : ℝ))
        (fun y => 4 * B y) hdm hdb (hi.const_mul 4) hdc)
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hsqrt : Tendsto (fun s => Real.sqrt (∫ y, d s y ∂ν)) (𝓝[J] t) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hsq.sqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [dist_eq_norm, Real.sqrt_eq_iff_mul_self_eq (integral_nonneg (fun y => sq_nonneg _))
    (norm_nonneg _), ← real_inner_self_eq_norm_mul_norm, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF s hs, hF t ht, Lp.coeFn_sub (F s) (F t)] with y h1 h2 h3
  simp only [real_inner_self_eq_norm_sq, h3, Pi.sub_apply, h1, h2]

namespace Linear

def growth (N : ℝ) (M : ℝ≥0) : ℝ := 1 + N ^ 2 * (M : ℝ) + 2 * N

variable {M : ℝ≥0} {a b N ω g : ℝ} {c : ℝ → ℝ} {u₀ v₀ : E} {u v : ℝ → E}

theorem growth_one (hN : 0 ≤ N) (M : ℝ≥0) : 1 ≤ growth N M := by
  unfold growth
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem derivative_bound (hω : ω ∈ Icc 0 N) (hg : g ∈ Icc 0 N)
    {C : ℝ} (hC : ‖C‖ ≤ M) (x z : E) :
    ‖field (ω ^ 2) (2 * g) C (x,z)‖ ≤ growth N M * ‖(x,z)‖ := by
  have h := (lipschitz hC (ω ^ 2) (2 * g) (E := E)).norm_le_mul
    (by simp [field]) (x,z)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [bound, growth, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, coe_nnNorm,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg zero_le_two hg.1)]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hω.1 hω.2 2) M.2))
    (mul_le_mul_of_nonneg_left hg.2 zero_le_two)

theorem growth_bound (h : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (hω : ω ∈ Icc 0 N) (hg : g ∈ Icc 0 N)
    (hc : ∀ t ∈ Icc a b, ‖c t‖ ≤ M) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖(u t,v t)‖ ≤ Real.exp (growth N M * (b-a)) * ‖(u₀,v₀)‖ := by
  have hk := zero_le_one.trans (growth_one (hω.1.trans hω.2) M)
  have hder := h.field_deriv
  have hbound := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivWithinAt.continuousOn hder)
    (fun r hr => right_deriv (hder r (Ico_subset_Icc_self hr)) hr)
    (δ := ‖(u₀,v₀)‖) (ε := 0) (K := growth N M)
    (by rw [h.initialU, h.initialV])
    (fun r hr => (derivative_bound hω hg (hc r (Ico_subset_Icc_self hr)) _ _).trans_eq
      (add_zero _).symm) t ht
  rw [gronwallBound_ε0, mul_comm] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl) hk)) (norm_nonneg _))

end Linear
end Damping.Local
