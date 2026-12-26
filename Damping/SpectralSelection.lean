module

public import Damping.SpectralNarrow
public import Damping.SparseWindows

@[expose] public section

/-!
# Narrow windows for the selected cascade

The envelope parameters are fixed before taking a large scale. The
operator-dependent spectral centres are chosen before the window radii.
Both the label bound and the active-edge bound control the whole window.
-/

noncomputable section
namespace Damping.Sparse
open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.Coupled Set Filter MeasureTheory
open Damping.Waits Damping.Clusters

variable {p K : ℕ} [NeZero p] {a f g lo hi : ℝ} {σ : Type*}
    {F : Family σ} {z : Param p} {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {B : E →ₗ.[ℝ] E} {γ φ : ℝ → ℝ}

theorem selected_narrow (H : Chosen F a f g lo hi K z)
    (hU : Spectral.Represents B U ω) (hB : IsSelfAdjoint B)
    (hrel : Kirchhoff.Weights.RelativelyDense (Kirchhoff.Weights.frequencySpectrum B))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : criterion γ φ < ⊤) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1) ∧
      ∃ k : ℕ, 1 ≤ k ∧ A ≤ a ^ (k-1) ∧ Admissible γ φ a A θ k ∧
      ∃ C₀ > 0, ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∃ c : Label → ℝ,
        (∀ i, c i ∈ Kirchhoff.Weights.frequencySpectrum B ∧ 2 ≤ c i ∧
          |c i - R * Ω a f g (factors z) i| ≤ C₀) ∧
        ∀ r : Label → ℝ, ∃ N : Narrow Label U ω γ c r,
          (∀ i, N.windows.hi i ≤ A * freq R a i.1) ∧
          (∀ m i, i ∈ activeAt m → N.windows.hi i ≤ A * freq R a (m/4)) := by
  have hf : Converges γ φ := (finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hfin
  obtain ⟨A,hA,θ,hθ,hθ',hreg,k,hk,hshift,had,_,hcap⟩ := schedule_for_chosen H hγ hφ hf
  obtain ⟨C₀,hC₀,L,_,hpick⟩ := hU.narrow (ι := Label) hB hrel
  refine ⟨A,hA,θ,hθ,hθ',hreg,k,hk,hshift,had,C₀,hC₀,?_⟩
  filter_upwards [hcap C₀,separated_targets H L (2*C₀+2)] with R hR hs
  obtain ⟨c,hc,hwin⟩ := hpick (fun i => R * Ω a f g (factors z) i) hs.1 hs.2
  refine ⟨hR.1,c,hc,?_⟩
  intro r
  obtain ⟨N⟩ := hwin γ hγ r
  have hclose (i) : |N.windows.hi i - c i| ≤ 1 := by
    have hlo : c i ≤ N.windows.hi i := (N.centre_mem i).2
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith only [N.window_hi i]
  have hb i := hR.2 c (fun j => (hc j).2.2) i (N.windows.hi i) (hclose i)
  exact ⟨N,fun i => (hb i).2.1,fun m i hi' => (hb i).2.2 m hi'⟩

end Damping.Sparse
