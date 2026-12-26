module

public import Weights.ChartRadialDefs

@[expose] public section

/-!
# Uniform quadratic estimates for a positive chart cometric

Bounds for the quadratic form and its reciprocal on the unit sphere
suffice. This argument also covers the zero-dimensional space, where
there are no unit vectors.
-/

noncomputable section

open Set Metric
open scoped ContDiff RealInnerProductSpace Topology

namespace Kirchhoff.Weights.Domains.Chart

variable {d : ℕ} {G : Space d → Space d →L[ℝ] Space d} {V : Set (Space d)} {a : Space d}

/-- A common pair of constants works in all directions and at every
point in a small closed ball. -/
theorem metric_bounds (hg : ContDiffOn ℝ ∞ G V)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u,u⟫) (ha : V ∈ 𝓝 a) :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ closedBall a ε ⊆ V ∧
      ∀ x ∈ closedBall a ε, ∀ u, c * ‖u‖ ^ 2 ≤ ⟪G x u,u⟫ ∧
        ⟪G x u,u⟫ ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp ha
  let K := closedBall a ε ×ˢ sphere (0 : Space d) 1
  let f := fun z : Space d × Space d => ⟪G z.1 z.2,z.2⟫
  have hK : IsCompact K := (isCompact_closedBall a ε).prod (isCompact_sphere 0 1)
  have hg' : ContinuousOn (fun z : Space d × Space d => G z.1) K :=
    hg.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hsub hz.1)
  have hc : ContinuousOn f K :=
    (hg'.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  have hf (z : Space d × Space d) (hz : z ∈ K) : 0 < f z := by
    refine hp _ (hsub hz.1) _ ?_
    have hv : ‖z.2‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz.2
    exact norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (hc.inv₀ fun z hz => (hf z hz).ne')
  have hA' : 0 < max 1 A := lt_max_of_lt_left one_pos
  refine ⟨ε,1 / max 1 A,max 1 B,hε,one_div_pos.mpr hA',lt_max_of_lt_left one_pos,hsub,?_⟩
  intro x hx u
  by_cases hu : u = 0
  · simp [hu]
  let v := ‖u‖⁻¹ • u
  have hn := norm_ne_zero_iff.mpr hu
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖u‖⁻¹ • u from rfl, norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hn
  have hz : (x,v) ∈ K := ⟨hx,by simpa only [mem_sphere,dist_zero_right] using hv⟩
  have hlo : 1 / max 1 A ≤ f (x,v) := by
    rw [div_le_iff₀ hA']
    calc
      _ = f (x,v) * (f (x,v))⁻¹ := (mul_inv_cancel₀ (hf _ hz).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans ((hA _ hz).trans (le_max_right _ _))) (hf _ hz).le
  have hhi : f (x,v) ≤ max 1 B :=
    (le_abs_self _).trans ((hB _ hz).trans (le_max_right _ _))
  have he : f (x,v) * ‖u‖ ^ 2 = ⟪G x u,u⟫ := by
    have hvu : ‖u‖ • v = u := smul_inv_smul₀ hn u
    calc
      _ = ⟪G x (‖u‖ • v),‖u‖ • v⟫ := by
        simp only [f,map_smul,real_inner_smul_left,real_inner_smul_right]
        ring
      _ = _ := by rw [hvu]
  rw [← he]
  exact ⟨mul_le_mul_of_nonneg_right hlo (sq_nonneg _),
    mul_le_mul_of_nonneg_right hhi (sq_nonneg _)⟩

end Kirchhoff.Weights.Domains.Chart
