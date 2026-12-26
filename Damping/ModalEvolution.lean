module

public import Damping.Modal
public import Damping.Energy

@[expose] public section

/-!
# Two-time comparison for the modified modal energy

Both the Lipschitz constant and the cross-term coefficient are fixed
before choosing the spectral point or the two times. The direct
comparison for the modified energy has no factor of three. Such a
factor is needed only when returning to the original modal energy.
-/

noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace Damping.Modal

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
    {J : Set ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {G μ a : ℝ}

/-- The modified energy is uniformly coercive and obeys the exponential
comparison on every forward subinterval of every spectral solution. -/
theorem modified_evolution (h : Local.IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hμm : ∀ s ≥ 0, μ ≤ m s) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ LipschitzOnWith K m
        ((fun t => Local.strain ν ω (u t)) '' (J ∩ Ici a)) ∧
      ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ᵐ y ∂ν, 1 ≤ ω y →
        let c := fun t => m (Local.strain ν ω (u t))
        let R := fun t => Local.strainRate ν ω (u t) (v t)
        let e := fun t => energy (c t) (ω y • u t y) (v t y)
        let F := fun t => modified κ (g y / ω y) (c t) (ω y • u t y) (v t y)
        (∀ t ∈ J, e t / 2 ≤ F t ∧ F t ≤ 3 / 2 * e t) ∧
        ∀ s ∈ J ∩ Ici a, ∀ t ∈ J, s ≤ t →
          F t ≤ F s * Real.exp (2 / μ * variation K s R t - 2 * κ / 3 * g y * (t - s)) := by
  let S := fun t => Local.strain ν ω (u t)
  let R := fun t => Local.strainRate ν ω (u t) (v t)
  have hS₀ (t : ℝ) : 0 ≤ S t := Energy.strain_nonneg ν ω (u t)
  obtain ⟨B, _, hB⟩ := Energy.bounds h hJ hω hmω hg hmg hG hgG hm.continuousOn hμ hμm
  obtain ⟨K, hK, hLip⟩ := exists_range_lipschitz (S := S) (J := J ∩ Ici a) (B := B) hm
    (fun t ht => ⟨hS₀ t, (hB t ht.1 ht.2).1⟩)
  obtain ⟨κ, hκ, hκ₁, hsmall, hdamp⟩ := exists_kappa hμ (by positivity : 0 ≤ 2 * G)
  refine ⟨K, hK, hLip, κ, ⟨hκ, hκ₁⟩, h.modes.mono ?_⟩
  intro y hy hyω
  have hω' : 0 < ω y := zero_lt_one.trans_le hyω
  have hratio := ratio_bound hyω hG (hgG y)
  refine ⟨fun t _ => modified_bounds hμ (hμm _ (hS₀ t)) hκ.le hsmall
    (div_nonneg (hg y) hω'.le) hratio _ _, ?_⟩
  intro s hs t ht hst
  have hsub : Icc s t ⊆ J := hJ.out hs.1 ht
  have hs' : Icc s t ⊆ J ∩ Ici a :=
    fun _ hr => ⟨hsub hr, (mem_Ici.mp hs.2).trans hr.1⟩
  have hLip' := hLip.mono (image_mono hs')
  have hS : ContinuousOn S (Icc s t) := (h.continuousOn_strain hJ hω hmω).mono hsub
  have hR : ContinuousOn R (Icc s t) := (h.continuousOn_strainRate hω hmω).mono hsub
  have hc : ContinuousOn (fun r => m (S r)) (Icc s t) :=
    hLip'.continuousOn.comp hS (mapsTo_image _ _)
  have hx : ContinuousOn (fun r => ω y • u r y) (Icc s t) :=
    continuousOn_const.smul ((HasDerivWithinAt.continuousOn hy.du).mono hsub)
  have hv := (HasDerivWithinAt.continuousOn hy.dv).mono hsub
  have hcy := increment_le_variation hS hR (fun _ hr => Local.right_deriv
    ((h.hasDerivWithinAt_strain hJ hω hmω (hsub (Ico_subset_Icc_self hr))).mono hsub) hr)
    hLip'
  have he := modified_growth hst hμ hω' (hg y) hratio hκ.le hsmall hdamp hc
    (fun r _ => hμm _ (hS₀ r)) (continuousOn_variation (K : ℝ) hst hR)
    (fun _ hr => hasDerivWithinAt_variation (K : ℝ) hR hr)
    (fun r _ => mul_nonneg K.coe_nonneg (abs_nonneg (R r))) hcy hx hv
    (fun r hr =>
      ⟨(Local.right_deriv ((hy.du r (hsub (Ico_subset_Icc_self hr))).mono hsub) hr).const_smul _,
        Local.right_deriv ((hy.dv r (hsub (Ico_subset_Icc_self hr))).mono hsub) hr⟩)
  simpa only [variation_initial, sub_zero] using! he

end Damping.Modal
