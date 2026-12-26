module

public import Weights.PhaseSpectralReadings
public import Damping.SpectralEnvelope
public import Damping.SpectralFinite

@[expose] public section

/-!
# The operator conclusion at a fixed spectrum and scale

The argument uses the lower and upper bounds in Readings. It applies
both to general windows and to singleton spectral support.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Unified Damping Damping.Clusters Damping.Spectral Damping.SpectralTail
open MeasureTheory Set Filter
open Damping.Waits (ups short long)
open Unified.Join (envelope)

variable {Y B : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] {A : B →ₗ.[ℝ] B}
    {U : B ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ φ : ℝ → ℝ}
    {k : ℕ} {a R M L C β E δ α : ℝ} {c r : Label → ℝ}

theorem example_of_family (hA : IsSelfAdjoint A) (hn : Nonnegative A) (hU : Damping.Spectral.Represents A U ω)
    (hφ : Weight φ) (hfin : Converges γ φ) (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hE : 0 < E) (hδ : δ ≤ E/2) (hM : 1 ≤ M) (hL : 0 < L)
    (hk : 1 ≤ k) (hshift : M ≤ a ^ (k-1)) (hα : 0 < α) (hC : 0 ≤ C)
    (hw : Stage.Schedule a R (ups γ R a M) (short γ R a M) (long γ φ (Damping.Waits.tail γ φ) R a M k))
    {N : Narrow Label U ω γ c r} (hN : N.Readings φ a R M L k)
    (hs : 2 * (∑' i : Label, envelope (3*C) α (short γ R a M) i)^2 ≤ Damping.SpectralTail.retained E β / 2)
    (hP : PrefixFamily N hβ₁ E δ (envelope C α (short γ R a M)) (long γ φ (Damping.Waits.tail γ φ) R a M k)) :
    OperatorExample hA hn γ φ (δ / β^2) := by
  obtain ⟨d,hd,B',ℓ,hℓ,P,C₁,hC₁,μ,hμ,hprep⟩ := hP
  have hC' : 0 ≤ 3*C := by positivity
  exact N.example_of_prefixes hβ₁ hd hA hn hU hβ hE hδ hφ hfin hw.scale hw.growth
    hM hμ hC₁ hk hshift hN.cap (lower_tendsto hw.rpos hw.growth hL)
    (active hN hw.rpos hw.growth hL) hℓ
    (Join.envelope_nn hC' α (short γ R a M))
    (fun i => by simp only [envelope,mul_assoc,le_refl])
    (N.envelope_moments hw hα hC' hN.cap) hs P hprep

end Kirchhoff.Weights.Phase.Atomic
