module

public import Damping.SpectralReconstruction
public import Damping.SpectralScale
public import Damping.SpectralSmooth
public import Damping.SpectralRecover

@[expose] public section

/-!
# Physical-time Kirchhoff evolution and smooth graph curves

For the very same pair supplied by the spectral reconstruction, the
change of clock gives the law 1 + strain and the original damping.
The two H-valued curves are smooth in every power graph before and
after the change of clock.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Set Kirchhoff.Weights.Cluster
open scoped ContDiff

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ}
  {A : H →ₗ.[ℝ] H} {γ C : ℝ → ℝ} {T β : ℝ}
  [CompleteSpace H] [Countable ι]

theorem Windows.Solves.smooth_graphs {S : Windows ι U ξ} {u v : ℝ → S.Profile}
    (hs : S.Solves (Ico 0 T) γ C u v) (hγ : RegularDamping γ)
    (hu : S.Rapid (Ico 0 T) u) (hv : S.Rapid (Ico 0 T) v)
    (hc : EqOn C (fun t => β + ‖S.powerTotal (1/2) (u t)‖^2) (Ico 0 T)) :
    Spectral.SmoothPowers U ξ (Ico 0 T) (fun t => S.total (u t)) ∧
    Spectral.SmoothPowers U ξ (Ico 0 T) (fun t => S.total (v t)) := by
  have h := hs.smooth ordConnected_Ico (uniqueDiffOn_Ico 0 T) hγ hu hv hc
  have hp {q : ℝ} (hq : 0 ≤ q) := hs.smooth_power ordConnected_Ico (uniqueDiffOn_Ico 0 T) hγ hu hv hc hq
  exact ⟨⟨h.1,fun q hq => ⟨_,(hp hq).1,fun _ ht => hu.multiplies hq ht⟩⟩,
    ⟨h.2,fun q hq => ⟨_,(hp hq).2,fun _ ht => hv.multiplies hq ht⟩⟩⟩

/-- Physical clock and amplitudes for any family of positive windows. -/
theorem Windows.Solves.normalized {S : Windows ι U ξ} {u v : ℝ → S.Profile}
    (hs : S.Solves (Ico 0 T) (fun r => Real.sqrt β * γ r)
      (fun t => β + ‖S.powerTotal (1/2) (u t)‖^2) u v)
    (hA : Spectral.Represents A U ξ) (hT : 0 < T)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hγ : RegularDamping γ)
    (hu : S.Rapid (Ico 0 T) u) (hv : S.Rapid (Ico 0 T) v) :
    let b := Real.sqrt β
    let J := Ico 0 (b*T)
    let P := fun t => b⁻¹ • S.total (u (t/b))
    let Q := fun t => β⁻¹ • S.total (v (t/b))
    Spectral.Evolution U ξ (γ ∘ ξ) (fun s => 1 + s) J (P 0) (Q 0) P Q ∧
      Spectral.SmoothPowers U ξ J P ∧ Spectral.SmoothPowers U ξ J Q := by
  have hb := Real.sqrt_pos.mpr hβ
  have hb' : Real.sqrt β ≤ 1 := by simpa using Real.sqrt_le_sqrt hβ'
  have he := hs.evolution (m := fun s => β + s) (left_mem_Ico.mpr hT)
    ordConnected_Ico hA.2.1 hu hv (fun _ _ => rfl)
  have hp := hs.smooth_graphs (β := β) (hγ.reduce hb.le hb') hu hv (fun _ _ => rfl)
  refine ⟨?_,hp.1.rescale hb (Real.sqrt β)⁻¹,hp.2.rescale hb β⁻¹⟩
  simpa only [zero_div] using Spectral.Evolution.normalization
    (g := γ ∘ ξ) (P := fun t => S.total (u t)) (Q := fun t => S.total (v t)) hβ hA he

namespace Narrow
variable {c d r : ι → ℝ} (F : Narrow ι U ξ γ c r) (hβ' : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))
  {z : ℝ → ι → Pair} {h : ℝ → Curves (Balls β γ d r)}

theorem normalized (hA : Spectral.Represents A U ξ) (hT : 0 < T) (hβ : 0 < β)
    (hr : F.windows.Controlled (Ico 0 T) z h) (hm : F.Motion hβ' hd (Ico 0 T) z h) :
    let b := Real.sqrt β
    let J := Ico 0 (b*T)
    let P := fun t => b⁻¹ • F.windows.total
      (F.displacement hβ' hd (z (t/b)) (h (t/b)))
    let Q := fun t => β⁻¹ • F.windows.total (F.V hβ' hd (z (t/b)) (h (t/b)))
    Spectral.Evolution U ξ (γ ∘ ξ) (fun s => 1 + s) J (P 0) (Q 0) P Q ∧
      Spectral.SmoothPowers U ξ J P ∧ Spectral.SmoothPowers U ξ J Q :=
  (F.solves hβ' hd hr hm).normalized hA hT hβ hβ' F.regular
    (F.displacement_rapid hβ' hd hr) (F.velocity_rapid hβ' hd hr)

end Narrow
end Damping.Clusters
