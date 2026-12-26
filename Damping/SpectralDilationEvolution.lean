module

public import Damping.SpectralDilationLocal
public import Damping.SpectralDilationPowers
public import Damping.SpectralRecover
public import Damping.SpectralEquation

@[expose] public section

/-!
# Transport of the same solution through a frequency dilation

Both graph continuity and the almost-everywhere equations are
transported. The strong equation in every power domain is then
recovered with the original operator.
-/

noncomputable section
namespace Damping.Spectral
open MeasureTheory Set Filter Damping.SpectralTail

variable {H Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω g : Y → ℝ}
    {A B : H →ₗ.[ℝ] H} {P Q : ℝ → H} {b T : ℝ} {m : ℝ → ℝ}

theorem Evolution.dilate (h : Evolution U (fun y => b * ω y) (fun y => b * g y)
    m (Ico 0 T) (P 0) (Q 0) P Q) (hb : 0 < b) (hA : Represents A U ω) :
    Evolution U ω g m (Ico 0 (b*T)) (b • P 0) (Q 0)
      (fun t => b • P (t/b)) (fun t => Q (t/b)) := by
  obtain ⟨u,v,huv,hcoords⟩ := h.modal
  have ht : MapsTo (fun t => t / b) (Ico (0:ℝ) (b*T)) (Ico 0 T) :=
    fun _ h => scaled_time_mem hb h
  have he := huv.dilate hb hA.1 hA.2.1 (left_mem_Ico.mpr (mul_pos hb huv.start.2)) ht
  have hp (t : ℝ) (h : t ∈ Ico (0:ℝ) (b*T)) :
      ⇑(U (b • P (t/b))) =ᵐ[ν] fun y => b • u (t/b) y := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul b (U (P (t/b))), (hcoords _ (ht h)).1] with y h₁ h₂
    rw [h₁,Pi.smul_apply,h₂]
  simpa only [zero_div] using hA.recover (P := fun t => b • P (t/b))
    (Q := fun t => Q (t/b)) ordConnected_Ico he hp (fun _ h => (hcoords _ (ht h)).2)

theorem Evolution.dilate_iff (hb : 0 < b) (hA : Represents A U ω)
    (hB : Represents B U (fun y => b * ω y)) :
    Evolution U (fun y => b * ω y) (fun y => b * g y) m (Ico 0 T) (P 0) (Q 0) P Q ↔
    Evolution U ω g m (Ico 0 (b*T)) (b • P 0) (Q 0)
      (fun t => b • P (t/b)) (fun t => Q (t/b)) := by
  refine ⟨fun h => h.dilate hb hA,fun h => ?_⟩
  let X := fun t => b • P (t/b)
  let V := fun t => Q (t/b)
  have h' : Evolution U (fun y => b⁻¹ * (b * ω y)) (fun y => b⁻¹ * (b * g y))
      m (Ico 0 (b*T)) (X 0) (V 0) X V := by
    simpa only [inv_mul_cancel_left₀ hb.ne',X,V,zero_div] using h
  simpa only [inv_mul_cancel_left₀ hb.ne',X,V,zero_div,inv_smul_smul₀ hb.ne',
    div_inv_eq_mul,mul_div_cancel_right₀ _ hb.ne'] using h'.dilate (inv_pos.mpr hb) hB

theorem SmoothEvolution.dilate (h : SmoothEvolution B U (fun y => b * ω y)
    (fun y => b * g y) T P Q) (hb : 0 < b) (hA : Represents A U ω) :
    SmoothEvolution A U ω g (b*T) (fun t => b • P (t/b)) (fun t => Q (t/b)) := by
  have he : Evolution U ω g (fun s => 1+s) (Ico 0 (b*T)) (b • P (0/b)) (Q (0/b))
      (fun t => b • P (t/b)) (fun t => Q (t/b)) := by
    simpa only [zero_div] using h.solution.dilate hb hA
  exact he.smooth_equations hA (h.powers.1.dilate hb hA.2.1 b)
    (by simpa only [one_smul] using h.powers.2.dilate hb hA.2.1 1)

end Damping.Spectral
