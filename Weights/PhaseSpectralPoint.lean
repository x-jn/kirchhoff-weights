module

public import Damping.SpectralPrefix

@[expose] public section

/-!
# Eigenfrequencies and spectral windows

A prescribed eigenvector has singleton spectral support in every
multiplication representation. The lifted probability law on the
two-dimensional parameter ball is therefore concentrated at its mark.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cluster Damping.Clusters Damping.Clusters.Narrow Damping.Spectral MeasureTheory Set
variable {ι Y B : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] {A : B →ₗ.[ℝ] B}
    {U : B ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r : ι → ℝ} {β : ℝ}

/-- Frequencies of actual nonzero eigenvectors of the nonnegative operator. -/
def eigenfrequencies (A : B →ₗ.[ℝ] B) : Set ℝ :=
  {x | 0 ≤ x ∧ ∃ v : B, v ≠ 0 ∧ (v,x^2 • v) ∈ A.graph}

theorem eigen_projection (hU : Represents A U ω) {x : ℝ} (hx : x ∈ eigenfrequencies A) :
    ∃ g : B, ‖g‖ = 1 ∧ ∀ D : Set ℝ, MeasurableSet D → x ∈ D →
      projection U ω hU.1 D g = g := by
  obtain ⟨hx,v,hv,ha⟩ := hx
  have h := (hU.2.2 _ _).mp ha
  rw [map_smul] at h
  refine ⟨‖v‖⁻¹ • v,by simpa using (norm_smul_inv_norm (𝕜 := ℝ) hv),?_⟩
  intro D hD hmem
  rw [map_smul]
  apply congrArg (‖v‖⁻¹ • ·)
  apply U.injective
  apply Lp.ext
  filter_upwards [projection_ae U ω hU.1 hD v,h,Lp.coeFn_smul (x^2) (U v)]
    with y hy hz hw
  by_cases he : ω y = x
  · exact hy.trans (indicator_of_mem (show y ∈ ω ⁻¹' D from show ω y ∈ D by rw [he]; exact hmem) _)
  rw [hw,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hz
  have hz' : U v y = 0 := by
    by_contra hn
    have hsq := mul_right_cancel₀ hn hz
    exact he ((sq_eq_sq₀ hx (hU.2.1 y)).mp hsq).symm
  by_cases hd : y ∈ ω ⁻¹' D
  · rw [hy,indicator_of_mem hd]
  rw [hy,indicator_of_notMem hd,hz']

def Atoms (F : Narrow ι U ω γ c r) : Prop :=
  ∀ i, projection U ω F.meas {c i} (F.g i) = F.g i

theorem Atoms.marked {F : Narrow ι U ω γ c r} (h : Atoms F) (hβ : β ≤ 1) (i : ι) :
    ∀ᵐ q ∂F.windows.law (F.curve hβ F.centre_mem) i, q = origin β γ c r i := by
  have h₀ := spectralMeasure_support U ω F.meas (measurableSet_singleton _) (h i)
  unfold Windows.law curveMeasure packetMeasure
  apply (ae_map_iff (F.curve hβ F.centre_mem i).continuous.measurable.aemeasurable
    (measurableSet_singleton (origin β γ c r i))).mpr
  let P := projIcc _ _ (F.windows.ordered i)
  have hP : Measurable P := continuous_projIcc.measurable
  apply (ae_map_iff hP.aemeasurable
    ((F.curve hβ F.centre_mem i).continuous.measurable
      (measurableSet_singleton (origin β γ c r i)))).mpr
  filter_upwards [h₀] with x hx
  have he : x = c i := hx
  subst x
  have hp : P (c i) = ⟨c i,F.centre_mem i⟩ := projIcc_of_mem _ (F.centre_mem i)
  rw [hp]
  rfl

theorem narrow (hU : Represents A U ω) (hγ : Damping.RegularDamping γ)
    (he : ∀ i, c i ∈ eigenfrequencies A) (hc : ∀ i, 2 ≤ c i)
    (hd : Pairwise (fun i j => Disjoint
      (phaseWindow γ (c i) (r i)) (phaseWindow γ (c j) (r j)))) :
    ∃ F : Narrow ι U ω γ c r, Atoms F := by
  choose g hg hp using fun i => eigen_projection hU (he i)
  exact ⟨⟨hc,hγ,hU.1,hd,g,hg,fun i => hp i _ measurableSet_Icc
    (phaseWindow_bounds hγ (hc i)).1⟩,fun i => hp i _ (measurableSet_singleton _) rfl⟩

end Kirchhoff.Weights.Phase.Atomic
