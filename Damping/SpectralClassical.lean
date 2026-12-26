module

public import Damping.SpectralEquation
public import Damping.SpectralNormalized

@[expose] public section

/-!
# Smooth reconstruction in the original Hilbert space

All graph equations use the same trajectory as the physical spectral
solution. The time, displacement and velocity are normalized once.
-/

noncomputable section
namespace Damping.Clusters
open Set MeasureTheory Kirchhoff.Weights.Cluster

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : H →ₗ.[ℝ] H} {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν}
  {ω : Y → ℝ} {γ : ℝ → ℝ} {T β : ℝ} [CompleteSpace H] [Countable ι]

theorem Windows.Solves.classical {S : Windows ι U ω} {u v : ℝ → S.Profile}
    (hs : S.Solves (Ico 0 T) (fun r => Real.sqrt β * γ r)
      (fun t => β + ‖S.powerTotal (1/2) (u t)‖^2) u v)
    (hA : Spectral.Represents A U ω) (hT : 0 < T)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hγ : RegularDamping γ)
    (hu : S.Rapid (Ico 0 T) u) (hv : S.Rapid (Ico 0 T) v) :
    let b := Real.sqrt β
    Spectral.SmoothEvolution A U ω (γ ∘ ω) (b*T)
      (fun t => b⁻¹ • S.total (u (t/b))) (fun t => β⁻¹ • S.total (v (t/b))) := by
  obtain ⟨he,hp,hq⟩ := hs.normalized hA hT hβ hβ' hγ hu hv
  exact he.smooth_equations hA hp hq

theorem Narrow.classical {c d r : ι → ℝ} (F : Narrow ι U ω γ c r) (hβ' : β ≤ 1)
    (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))
    {z : ℝ → ι → Pair} {h : ℝ → Curves (Narrow.Balls β γ d r)}
    (hA : Spectral.Represents A U ω) (hT : 0 < T) (hβ : 0 < β)
    (hr : F.windows.Controlled (Ico 0 T) z h) (hm : F.Motion hβ' hd (Ico 0 T) z h) :
    let b := Real.sqrt β
    Spectral.SmoothEvolution A U ω (γ ∘ ω) (b*T)
      (fun t => b⁻¹ • F.windows.total (F.displacement hβ' hd (z (t/b)) (h (t/b))))
      (fun t => β⁻¹ • F.windows.total (F.V hβ' hd (z (t/b)) (h (t/b)))) :=
  (F.solves hβ' hd hr hm).classical hA hT hβ hβ' F.regular
    (F.displacement_rapid hβ' hd hr) (F.velocity_rapid hβ' hd hr)

end Damping.Clusters
