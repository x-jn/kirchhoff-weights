module

public import Damping.DecayGap
public import Damping.Spectral

@[expose] public section

/-!
# The gap as an operator spectrum condition

For real or complex scalars, use everywhere-defined bounded inverses
of shifts of the original graph. A left inverse on the real shifts
in [0,1) suffices because the spectral model then has frequency at
least one, and every shift outside the real ray admits a two-sided
bounded inverse in that model.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν}
    {A : H →ₗ.[𝕜] H} {ω : Y → ℝ}

/-- Spectrum of a possibly unbounded operator, using the full scalar field. -/
def unboundedSpectrum (A : H →ₗ.[𝕜] H) : Set 𝕜 :=
  {s | ¬ ∃ R : H →L[𝕜] H, (∀ y, (R y, y + s • R y) ∈ A.graph) ∧
    ∀ x z : H, (x,z) ∈ A.graph → R (z - s • x) = x}

theorem unboundedSpectrum_real {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : F →ₗ.[ℝ] F) :
    unboundedSpectrum B = Kirchhoff.Weights.operatorSpectrum B := by
  ext r
  unfold unboundedSpectrum Kirchhoff.Weights.operatorSpectrum
  simp only [mem_ofPred_eq]
  apply not_congr
  refine exists_congr fun R => ⟨?_,?_⟩
  · rintro ⟨hr,hl⟩
    exact ⟨hr,fun {x z} => hl x z⟩
  · exact fun h => ⟨h.right,fun _ _ hx => h.left hx⟩

private theorem bounded_symbol (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) {f : Y → 𝕜}
    (hf : AEStronglyMeasurable f ν) {C : ℝ} (hC : ∀ᵐ y ∂ν, ‖f y‖ ≤ C) :
    ∃ R : H →L[𝕜] H, ∀ x, ∀ᵐ y ∂ν, U (R x) y = f y * U x y := by
  have hbound (x : H) : ∀ᵐ y ∂ν, ‖f y * U x y‖ ≤ C * ‖U x y‖ := by
    filter_upwards [hC] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hmem (x : H) : MemLp (fun y => f y * U x y) 2 ν :=
    (Lp.memLp (U x)).of_le_mul (hf.mul (Lp.aestronglyMeasurable _)) (hbound x)
  let r (x : H) : H := U.symm ((hmem x).toLp _)
  have hr (x : H) : ∀ᵐ y ∂ν, U (r x) y = f y * U x y := by
    unfold r
    rw [U.apply_symm_apply]
    exact (hmem x).coeFn_toLp
  have ha (x z : H) : r (x+z) = r x + r z := by
    apply U.injective
    rw [map_add U (r x) (r z)]
    apply Lp.ext
    filter_upwards [hr (x+z),hr x,hr z,Lp.coeFn_add (U x) (U z),
      Lp.coeFn_add (U (r x)) (U (r z))] with y hy hx hz hs hs'
    rw [hy, map_add, hs, Pi.add_apply, mul_add, hs', Pi.add_apply, hx, hz]
  have hm (c : 𝕜) (x : H) : r (c • x) = c • r x := by
    apply U.injective
    rw [map_smul U c (r x)]
    apply Lp.ext
    filter_upwards [hr (c • x),hr x,Lp.coeFn_smul c (U x),
      Lp.coeFn_smul c (U (r x))] with y hy hx hs hs'
    rw [hy,map_smul,hs,Pi.smul_apply,hs',Pi.smul_apply,hx,smul_eq_mul,smul_eq_mul]
    exact mul_left_comm _ _ _
  let L : H →ₗ[𝕜] H := { toFun := r, map_add' := ha, map_smul' := hm }
  have hle (x : H) : ‖L x‖ ≤ C * ‖x‖ := by
    have h : ‖U (r x)‖ ≤ C * ‖U x‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hr x,hbound x] with y hy h
      rw [hy]
      exact h
    rw [U.norm_map, U.norm_map] at h
    exact h
  exact ⟨L.mkContinuous C hle, hr⟩

private theorem ray_separation {s : 𝕜}
    (hs : s ∉ (fun r : ℝ => (r : 𝕜)) '' Ici 1) :
    ∃ ε > (0 : ℝ), ∀ r ≥ (1 : ℝ), ε ≤ ‖(r : 𝕜) - s‖ := by
  have hcl : IsClosed ((fun r : ℝ => (r : 𝕜)) '' Ici 1) :=
    (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).isometry.isClosedEmbedding.isClosedMap _ isClosed_Ici
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hcl.isOpen_compl.mem_nhds hs)
  refine ⟨ε,hε,fun r hr => ?_⟩
  rw [← dist_eq_norm]
  exact not_lt.mp fun h => hball (Metric.mem_ball.mpr h) ⟨r,hr,rfl⟩

theorem Represents.spectrum_subset_of_gap (hU : Represents A U ω)
    (hg : ∀ᵐ y ∂ν, 1 ≤ ω y) :
    unboundedSpectrum A ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1 := by
  intro s hs
  by_contra hnot
  obtain ⟨ε,hε,hsep⟩ := ray_separation hnot
  let f (r : ℝ) : 𝕜 := (((max 1 r : ℝ) : 𝕜) - s)⁻¹
  have hf : Continuous f := by
    apply Continuous.inv₀
    · exact (RCLike.continuous_ofReal.comp (continuous_const.max continuous_id)).sub
        continuous_const
    · intro r
      exact norm_pos_iff.mp (hε.trans_le (hsep _ (le_max_left 1 r)))
  let w (y : Y) := f (ω y ^ 2)
  have hw : AEStronglyMeasurable w ν :=
    hf.comp_aestronglyMeasurable (hU.1.pow_const 2).aestronglyMeasurable
  have hb : ∀ᵐ y ∂ν, ‖w y‖ ≤ ε⁻¹ := by
    refine Eventually.of_forall fun y => ?_
    unfold w f
    rw [norm_inv]
    exact one_div_le_one_div_of_le hε (hsep _ (le_max_left _ _)) |>
      (fun h => by simpa only [one_div] using h)
  obtain ⟨R,hR⟩ := bounded_symbol U hw hb
  have h₁ : ∀ᵐ y ∂ν, 1 ≤ (ω y)^2 := hg.mono fun y hy => by nlinarith
  have hc (x : H) : ∀ᵐ y ∂ν, (((ω y ^ 2 : ℝ) : 𝕜) - s) * U (R x) y = U x y := by
    filter_upwards [h₁,hR x] with y hy h
    have hne := norm_pos_iff.mp (hε.trans_le (hsep _ hy))
    rw [h]
    unfold w f
    rw [max_eq_right hy, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  apply hs
  refine ⟨R,?_,?_⟩
  · intro x
    rw [hU.2.2,map_add,map_smul]
    filter_upwards [hc x,Lp.coeFn_add (U x) (s • U (R x)),Lp.coeFn_smul s (U (R x))]
      with y hy ha hm
    rw [ha,Pi.add_apply,hm,Pi.smul_apply,RCLike.real_smul_eq_coe_smul (K := 𝕜),
      smul_eq_mul,smul_eq_mul]
    rw [sub_mul] at hy
    exact eq_sub_iff_add_eq.mp hy.symm
  · intro x z hxz
    apply U.injective
    apply Lp.ext
    filter_upwards [h₁,hc (z - s • x),(hU.2.2 x z).mp hxz,
      Lp.coeFn_sub (U z) (s • U x), Lp.coeFn_smul s (U x)] with y hy h he hsub hsmul
    have hne := norm_pos_iff.mp (hε.trans_le (hsep _ hy))
    apply mul_left_cancel₀ hne
    rw [h, map_sub, map_smul, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, he,
      RCLike.real_smul_eq_coe_smul (K := 𝕜),smul_eq_mul,smul_eq_mul,sub_mul]

theorem resolventBelowOne_iff_spectrum [CompleteSpace H]
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) :
    ResolventBelowOne A ↔ unboundedSpectrum A ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1 := by
  constructor
  · intro hgap
    obtain ⟨s,μ,hμ,V,ξ,hV⟩ := exists_representation hA hnn
    let _ : ∀ i, IsFiniteMeasure (μ i) := hμ
    exact hV.spectrum_subset_of_gap (hV.gap hgap)
  · intro hgap r _ hr
    have hn : (r : 𝕜) ∉ unboundedSpectrum A := by
      intro he
      obtain ⟨t,ht,ht'⟩ := hgap he
      have heq : t = r := RCLike.ofReal_injective ht'
      exact hr.not_ge (heq ▸ ht : r ∈ Ici (1 : ℝ))
    unfold unboundedSpectrum at hn
    simp only [mem_ofPred_eq, not_not] at hn
    obtain ⟨R,_,hR⟩ := hn
    exact ⟨R,hR⟩

end Damping.Spectral
