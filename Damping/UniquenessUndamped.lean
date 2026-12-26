module

public import Damping.DichotomyBorel
public import Damping.UniquenessPhysical

@[expose] public section

/-!
# The undamped specialization on a general spectrum

No budget for the approximating energy drops is needed in the absence
of damping. Energy conservation is used directly on the limiting
solution, and the same physical trajectory has no strong terminal trace.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Clusters Damping.Spectral Damping.Energy Damping.Local

variable {H Y ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [Countable ι] [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {S : Windows ι F ω} {A : H →ₗ.[ℝ] H}
  {β T E : ℝ} {τ p : ℕ → ℝ} {c : ℝ → ℝ} {x z : ℝ → S.Profile}

theorem undamped_windows (hA : Represents A F ω)
    (hx : S.Rapid (Ico 0 T) x) (hz : S.Rapid (Ico 0 T) z)
    (hmot : S.PairMotion (Ico 0 T) (fun _ => 0) c x z)
    (hc : EqOn c (fun t => β + ‖S.total (x t)‖ ^ 2) (Ico 0 T))
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hdiv : Tendsto p atTop atTop) (hβ : 0 < β) (hE : 0 < E)
    (hinit : total ν ω (fun r => β+r) (S.coord (S.unweight (x 0))) (S.coord (z 0)) = E)
    {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i) (hs : Summable ε)
    (hsmall : (∑' i, ε i) ≤ retained E β / 2)
    (hpass : ∀ j, ∀ t ∈ Ico (τ j) (τ (j+1)), ∀ i,
      p j ≤ S.lo i ∨ ‖x t i‖ ^ 2 + ‖z t i‖ ^ 2 ≤ ε i) :
    let T' := Real.sqrt β * T
    let U := physicalU S β x
    let V := physicalV S β z
    Evolution F ω (fun _ => 0) (fun r => 1+r) (Ico 0 T') (U 0) (V 0) U V ∧
    OperatorBlowup F ω T' U V ∧
    (∀ t ∈ Ico 0 T',
      total ν ω (fun s => 1+s)
        (fun y => (Real.sqrt β)⁻¹ • S.coord (S.unweight (x (t / Real.sqrt β))) y)
        (fun y => β⁻¹ • S.coord (z (t / Real.sqrt β)) y) = E / β ^ 2) ∧
    ∀ J : Set ℝ, J.OrdConnected → T' ∈ J →
      ¬ ∃ W R, Evolution F ω (fun _ => 0) (fun r => 1+r) J (U 0) (V 0) W R := by
  have hT : 0 < T := h₀ ▸ hτ.gt_of_tendsto hlim 0
  have hcomp := hmot.kirchhoff (m := fun r => β+r) hc
  have hsol := hcomp.isSolution (m := fun r => β+r) (left_mem_Ico.mpr hT) hA.2.1
    hx.unweight hz (fun _ _ => rfl)
  have hbal (t : ℝ) (ht : t ∈ Ico 0 T) :
      total ν ω (fun r => β+r) (S.coord (S.unweight (x t))) (S.coord (z t)) = E :=
    (conserved hsol ordConnected_Ico hA.2.1 hA.1
      (continuous_const.add continuous_id).continuousOn ht).trans hinit
  have hm : S.PairMotion (Ico 0 T) (fun _ => Real.sqrt β * 0) c x z := by
    simpa only [mul_zero] using hmot
  obtain ⟨hphys,hbl,_,_,hno⟩ := physical_windows hA Damping.Dichotomy.regular_zero
    hx hz hm hc hτ h₀ hlim hdiv hβ hE (δ := 0) (half_pos hE).le hinit
    (fun t ht => by rw [sub_zero, hbal t ht]) hε hs hsmall hpass
  refine ⟨hphys,hbl,?_,hno⟩
  intro t ht
  rw [scaled_total hβ, hbal _ (scaled_time_mem (Real.sqrt_pos.mpr hβ) ht)]

end Damping.SpectralTail
