module

public import Weights.BoundaryRegularSpatial
public import Weights.DomainLocalCutoff
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Identifying a weak gradient in the interior

Localization takes place around the support of a test, which may be
arbitrarily close to the boundary. Only interior smoothness is required.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology Manifold

variable {d : ℕ} {Ω : Set (Space d)}

theorem test_near_support (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : Space d → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (η : Test Ω) :
    ∃ θ : Test Ω, ∀ x ∈ tsupport η.f, θ.f =ᶠ[𝓝 x] f := by
  have hd : Disjoint Ωᶜ (tsupport η.f) :=
    Set.disjoint_left.mpr fun _ hx hy => hx (η.inside hy)
  obtain ⟨χ,hχ₀,hχ₁,-⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Space d) (n := ⊤) ho.isClosed_compl (isClosed_tsupport η.f) hd
  have hχ : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
  have hi : tsupport (⇑χ) ⊆ Ω := by
    intro x hx
    by_contra hn
    have h0 : (χ : Space d → ℝ) =ᶠ[𝓝 x] 0 :=
      hχ₀.filter_mono (nhds_le_nhdsSet (show x ∈ Ωᶜ from hn))
    exact notMem_tsupport_iff_eventuallyEq.mpr h0 hx
  have hc : HasCompactSupport (⇑χ) :=
    hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (hi.trans subset_closure)
  refine ⟨⟨(⇑χ) * f, mul_contDiffOn ho hχ hf hi, hc.mul_right,
    tsupport_mul_subset_left.trans hi⟩, ?_⟩
  intro x hx
  filter_upwards [hχ₁.filter_mono (nhds_le_nhdsSet hx)] with y hy
  change χ y * f y = f y
  rw [hy, one_mul]

/-- Compactness of the test support suffices even if the ambient open
set is unbounded. -/
theorem test_near_support_open (ho : IsOpen Ω)
    {f : Space d → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (η : Test Ω) :
    ∃ θ : Test Ω, ∀ x ∈ tsupport η.f, θ.f =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr⟩ := η.compact.isBounded.subset_ball 0
  let V := Ω ∩ Metric.ball 0 r
  have hv : V ⊆ Ω := inter_subset_left
  have hb : Bornology.IsBounded V := Metric.isBounded_ball.subset inter_subset_right
  let ξ : Test V := ⟨η.f,η.smooth,η.compact,subset_inter η.inside hr⟩
  obtain ⟨θ,hθ⟩ := test_near_support (ho.inter Metric.isOpen_ball) hb (hf.mono hv) ξ
  exact ⟨⟨θ.f,θ.smooth,θ.compact,θ.inside.trans hv⟩,hθ⟩

/-- The ordinary coordinate derivative of an interior-smooth representative
is the corresponding weak gradient component, for either form domain. -/
theorem gradient_ae_partialD_open (ho : IsOpen Ω)
    {u : H Ω} {g : Grad Ω} (hg : IsWeakGradient u g)
    {f : Space d → ℝ} (he : f =ᵐ[μ Ω] u) (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin d) :
    partialD i f =ᵐ[μ Ω] g i := by
  have hu := ((Lp.memLp (g i)).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hi : LocallyIntegrableOn (partialD i f) Ω (μ Ω) :=
    (BoundaryJet.partialD_smooth ho hf i).continuousOn.locallyIntegrableOn ho.measurableSet
  have h := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.sub hu) (by
    intro a ha hc hsub
    let η : Test Ω := ⟨a,ha,hc,hsub⟩
    obtain ⟨θ,hθ⟩ := test_near_support_open ho hf η
    have hv : ⟪θ.val, (η.der i).val⟫ = ⟪u, (η.der i).val⟫ := by
      rw [Test.inner_val, Test.inner_val]
      apply integral_congr_ae
      filter_upwards [θ.val_ae,he] with x hx hfx
      by_cases hmem : x ∈ tsupport (η.der i).f
      · have hx' : x ∈ tsupport η.f := tsupport_fderiv_apply_subset ℝ (dir i) hmem
        rw [hx, (hθ x hx').eq_of_nhds, hfx]
      · rw [image_eq_zero_of_notMem_tsupport hmem, zero_mul, zero_mul]
    have hz : ⟪(θ.der i).val - g i, η.val⟫ = 0 := by
      rw [inner_sub_left, θ.by_parts, hg η i, hv, sub_self]
    rw [η.inner_val] at hz
    refine (integral_congr_ae ?_).trans hz
    filter_upwards [(θ.der i).val_ae, Lp.coeFn_sub (θ.der i).val (g i)] with x hx hs
    change η.f x * (partialD i f x - g i x) = η.f x * _
    by_cases hmem : x ∈ tsupport η.f
    · rw [hs, Pi.sub_apply, hx]
      exact congrArg (fun z => η.f x * (z - g i x))
        (partialD_congr (hθ x hmem) i).eq_of_nhds.symm
    · rw [image_eq_zero_of_notMem_tsupport hmem, zero_mul, zero_mul])
  filter_upwards [h, ae_restrict_mem ho.measurableSet] with x hx hmem
  exact sub_eq_zero.mp (hx hmem)

/-- The same identification in a bounded chart. -/
theorem gradient_ae_partialD (ho : IsOpen Ω) (_hb : Bornology.IsBounded Ω)
    {u : H Ω} {g : Grad Ω} (hg : IsWeakGradient u g)
    {f : Space d → ℝ} (he : f =ᵐ[μ Ω] u) (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin d) :
    partialD i f =ᵐ[μ Ω] g i :=
  gradient_ae_partialD_open ho hg he hf i

end Kirchhoff.Weights.Domains
