module

public import Unified.StagePeriodic
public import Unified.SelectSigned

@[expose] public section

/-!
# Separation of returns from the central flight

The mark of the last incoming return is read at the last node of the
whole box. Its equality with the mark before the step is checked at
the center, where the owner has already changed.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Finset
open Forecast (Parameter Orbit State)
open Loss (modelGap)

variable {σ : Type} {p M K s : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R β μ : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {F : ℕ → Parameter → Orbit Label} {t : Forecast.State Label}

omit [NeZero p] in
theorem return_mark (hs : s ∈ Ico (c.center M) c.N)
    (h : modelGap μ (c.center M + c.out M) s < 1) :
    s ≠ c.center M + c.out M ∧ c.mark (s+1) = c.mark s ∧
    (c.mark s = M ∨ c.mark s = M+1) := by
  have hne : s ≠ c.center M + c.out M := by
    intro he
    rw [he] at h
    simp [modelGap,Damping.Extension.cutDistance] at h
  obtain ⟨hs,ht⟩ := mem_Ico.mp hs
  have he : c.mark s = if s ≤ c.center M + c.out M then M else M+1 := by
    rw [mark,c.owner_eq hs ht]
  refine ⟨hne,?_,by rw [he]; split <;> simp⟩
  rw [he]
  rcases Nat.eq_or_lt_of_le ht with hf|hf
  · have hc : c.center M + c.out M < c.N := by
      unfold N center
      rw [Damping.Waits.middle_succ]
      unfold Damping.Waits.edgeSteps
      omega
    rw [show s+1 = c.center (M+1) from hf,c.mark_center,ite_eq_right (by omega)]
  · rw [mark,c.owner_eq (hs.trans (Nat.le_succ _)) hf]
    split <;> split <;> omega

omit [NeZero p] in
theorem forecast_switch
    (hs : s ∈ Ico (c.center M) c.N)
    (h : modelGap μ (c.center M + c.out M) s < 1) :
    let g := Select.candidateStart a R β ω γ K M (F M) (F (M+1)) t
    c.forecastOrbit g s =
      Forecast.inClock a M (c.mark s) (F (c.mark s)) (c.forecastParam g s) := by
  intro g
  have hne := (return_mark hs h).1
  obtain ⟨hs,ht⟩ := mem_Ico.mp hs
  rw [forecastOrbit,Forecast.leg,Forecast.mark,mark,c.owner_eq hs ht]
  by_cases hf : s ≤ c.center M + c.out M
  · rw [ite_eq_left hf,ite_eq_left (show s-c.center M < c.out M by omega)]
    rfl
  · rw [ite_eq_right hf,ite_eq_right (show ¬ s-c.center M < c.out M by omega)]
    rfl

end Kirchhoff.Unified.Stage.Restore.Clock
