module

public import Damping.SpectralReady
public import Damping.SpectralFinite
public import Damping.SpectralConstruction

@[expose] public section

/-!
# Application to relatively dense spectra

The finite construction is the remaining dynamical hypothesis here.
Everything after the finite estimates, including compactness and the
identification of the limiting equation, is proved. The rate of decay
of the loss is used after the family of waits has been chosen.
-/

noncomputable section
namespace Damping.Spectral
open Set MeasureTheory Filter Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.PassiveRoute Kirchhoff.Weights.Coupled
open Damping.Clusters
open Damping.Waits (criterion)
open scoped Topology

universe u
variable {p K : ℕ} [NeZero p] {a f g lo hi : ℝ} {σ : Type*}
    {F : Family σ} {z : Param p}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ}

/-- The same scale pays for the loss, passive estimates and spectral
widths. Its lower bound is taken only after fixing the wait family. -/
theorem example_of_finite_construction {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}
    (hA : IsSelfAdjoint A) (hn : Nonnegative A) (hU : Represents A U ω)
    (hrel : Kirchhoff.Weights.RelativelyDense (Kirchhoff.Weights.frequencySpectrum A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : criterion γ φ < ⊤)
    (hz : Chosen F a f g lo hi K z)
    (hbuild : FiniteConstruction U ω γ φ a K (Ω a f g (factors z)))
    {ε : ℝ} (hε : 0 < ε) : OperatorExample hA hn γ φ ε := by
  obtain ⟨M,hM,θ,hθ,hθ',hreg,k,hk,hshift,had,C₀,hC₀,hready⟩ :=
    Sparse.selected_ready hz hU hA hrel hγ hφ hfin
  obtain ⟨α,C,β,E,D,hα,hC,hβ₀,hβ,hE,hbuild'⟩ :=
    hbuild M θ k hM hθ hθ' hreg hk hshift had C₀ hC₀
  obtain ⟨R₀,hR₀,hscale⟩ := hready α (3*C) β E D hα (by positivity) hE
  have hf := Kirchhoff.Unified.Stage.Family.of_admissible hz.grows had
  have ht := (hf.total_tendsto.const_mul D).div_const (β^2)
  rw [mul_zero,zero_div] at ht
  obtain ⟨R,hpre,hR,hcost⟩ :=
    (hbuild'.and_eventually ((eventually_ge_atTop R₀).and (ht.eventually_le_const hε))).exists
  obtain ⟨hr,hδ,hdiv,hb₀,_,hsmall,c,hc,hwin⟩ := hscale R hR
  obtain ⟨N,hcap,hact,hfreq,hmom⟩ := hwin (fun i => Waits.freq R a i.1)
  obtain ⟨d,hd,B,ℓ,hℓ,P,C₁,hC₁,μ,hμ,hprep⟩ :=
    hpre hr c (fun i => (hc i).2.2) N hcap hact
  have hi : Converges γ φ := (Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hfin
  refine OperatorExample.mono ?_ hcost
  exact N.example_of_prefixes hβ hd hA hn hU hβ₀ hE hδ hφ hi (hR₀.trans hR)
    hz.grows hM hμ hC₁ hk hshift hcap hdiv hfreq hℓ hb₀
    (fun i => by simp only [Kirchhoff.Unified.Join.envelope,mul_assoc,le_refl])
    hmom hsmall P hprep

/-- The model is constructed here from the graph assumptions alone. -/
theorem operator_of_prefixes (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : Kirchhoff.Weights.RelativelyDense (Kirchhoff.Weights.frequencySpectrum A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : criterion γ φ < ⊤)
    (hz : Chosen F a f g lo hi K z)
    (hbuild : ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y)
      (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ), Represents A U ω →
        FiniteConstruction U ω γ φ a K (Ω a f g (factors z))) :
    ∀ ε : ℝ, 0 < ε → OperatorExample hA hn γ φ ε := by
  obtain ⟨s,μ,_,U,hU⟩ := representation_grid hA hn
  exact fun _ hε => example_of_finite_construction hA hn hU hrel hγ hφ hfin hz
    (hbuild _ _ U (grid s) hU) hε

end Damping.Spectral
