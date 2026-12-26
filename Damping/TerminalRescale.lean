module

public import Damping.TerminalEquations

@[expose] public section

/-!
# Return from the damped shifted equation to unit baseline

The damping multiplier before the change of time is 2√β γ(λ).
The new time variable is √β times the old time, hence the final
multiplier is exactly 2γ(λ).
Adapted from Jianuo Xu, Kirchhoff/PDE/Rescale.lean,
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743 (CC BY 4.0).
-/

noncomputable section
namespace Damping.Terminal.Modes

open Kirchhoff Kirchhoff.Rescale Set Filter
open scoped Topology

variable {β T t : ℝ} {γ : ℝ → ℝ} {x v : ℝ → ℕ → ℝ} (h : Modes β γ T x v)

include h in
theorem normalized_dv (hb : 0 < β) :
    ∀ t ∈ Ico 0 (√β * T), ∀ n, HasDerivWithinAt (fun s => V β v s n)
      (-(freq n * (1 + modalStrain (X β x) t)) * X β x t n -
        2 * γ (freq n) * V β v t n) (Ici 0) t := by
  intro t ht n
  apply (deriv_scale hb (h.dv _ (time_mem hb ht) n) β).congr_deriv
  rw [coefficient hb h.rapidX ht, X, V]
  have hr := Real.sqrt_pos_of_pos hb
  field_simp

include h in
theorem normalize (hb : 0 < β) : Modes 1 γ (√β * T) (X β x) (V β v) := by
  refine ⟨rapid hb h.rapidX _, rapid hb h.rapidV _, ?_, ?_⟩
  · intro t ht n
    apply (deriv_scale hb (h.dx _ (time_mem hb ht) n) (√β)).congr_deriv
    rw [mul_one_div, div_div, Real.mul_self_sqrt hb.le, mul_div_assoc]
    rfl
  · simpa only [Real.sqrt_one,mul_one,neg_mul] using h.normalized_dv hb

include h in
theorem energy (hb : 0 < β) (ht : t ∈ Ico 0 (√β * T)) :
    modalEnergy 1 (X β x) (V β v) t = modalEnergy β x v (t / √β) / β ^ 2 := by
  rw [modalEnergy, modalEnergy, strain_X hb h.rapidX ht, strain_V hb h.rapidV ht]
  field_simp

end Damping.Terminal.Modes
