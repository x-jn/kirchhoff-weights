module

public import Damping.TerminalPacket
public import Kirchhoff.Analysis.Trace

@[expose] public section

/-!
# Modal trace and its energy after rescaling

Passivity gives all polynomial moments of the terminal coordinates. These
coordinates retain at most one quarter of the initial energy. This estimate
is separate from the loss through the damping term.
-/

noncomputable section
namespace Damping.Terminal.Approximation.Trajectory

open Kirchhoff Set Filter
open scoped Topology

variable {β E : ℝ} {γ : ℝ → ℝ} {P : Approximation β E γ} (S : P.Trajectory)

theorem endpoint_rapid (k : ℕ) :
    Summable (fun n => freq n ^ k * |S.x S.T n|) ∧
    Summable (fun n => freq n ^ k * |S.v S.T n|) := by
  constructor
  · exact Summable.of_nonneg_of_le (fun n => by unfold freq; positivity)
      (fun n => mul_le_mul_of_nonneg_left (S.endpoint n).1
        (by unfold freq; positivity)) (P.rapid k)
  · exact Summable.of_nonneg_of_le (fun n => by unfold freq; positivity)
      (fun n => mul_le_mul_of_nonneg_left (S.endpoint n).2
        (by unfold freq; positivity)) (P.rapid k)

theorem endpoint_sq :
    Summable (fun n => S.x S.T n ^ 2) ∧ Summable (fun n => S.v S.T n ^ 2) :=
  ⟨Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => sq_le_sq.mpr ((S.endpoint n).1.trans (le_abs_self _))) P.square,
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => sq_le_sq.mpr ((S.endpoint n).2.trans (le_abs_self _))) P.square⟩

theorem endpoint_energy : modalEnergy β S.x S.v S.T ≤ E / 4 := by
  have hx : modalStrain S.x S.T ≤ ∑' n, P.A n ^ 2 :=
    S.endpoint_sq.1.tsum_le_tsum
      (fun n => sq_le_sq.mpr ((S.endpoint n).1.trans (le_abs_self _))) P.square
  have hv : modalStrain S.v S.T ≤ ∑' n, P.A n ^ 2 :=
    S.endpoint_sq.2.tsum_le_tsum
      (fun n => sq_le_sq.mpr ((S.endpoint n).2.trans (le_abs_self _))) P.square
  have hx₀ := strain_nonneg S.x S.T
  have hx₁ : modalStrain S.x S.T ≤ 1 := by linarith [P.energy_le,P.small]
  unfold modalEnergy
  nlinarith only [P.small,hx,hv,mul_le_mul_of_nonneg_right hx₁ hx₀,mul_le_mul_of_nonneg_right P.hβ.2 hx₀]

/-- Coefficient trace expressed in the normalized energy space. -/
def trace : EnergySeq × EnergySeq :=
  Trace.normalized P.hβ.1 S.endpoint_sq.1.hasSum S.endpoint_sq.2.hasSum

theorem trace_limits (n : ℕ) :
    Tendsto (fun t => Rescale.X β S.x t n) (𝓝[<] (√β * S.T)) (𝓝 (S.trace.1 n)) ∧
    Tendsto (fun t => Rescale.V β S.v t n) (𝓝[<] (√β * S.T)) (𝓝 (S.trace.2 n)) :=
  Rescale.limits (x := S.x) (v := S.v) (p := S.x S.T) (q := S.v S.T) P.hβ.1
    (fun n => (S.contX n).continuousWithinAt.tendsto)
    (fun n => (S.contV n).continuousWithinAt.tendsto) n

theorem trace_energy :
    Trace.energy S.trace = modalEnergy β S.x S.v S.T / β^2 := by
  have hb := P.hβ.1
  obtain ⟨hX,hV⟩ := Rescale.terminal_sums hb S.endpoint_sq.1.hasSum S.endpoint_sq.2.hasSum
  rw [Trace.energy_eq]
  change Rescale.traceEnergy (fun n => S.x S.T n / √β) (fun n => S.v S.T n / β) = _
  rw [Rescale.traceEnergy,hX.tsum_eq,hV.tsum_eq,modalEnergy]
  unfold modalStrain
  field_simp

theorem trace_energy_le : Trace.energy S.trace ≤ (E / β^2) / 4 := by
  rw [S.trace_energy,div_right_comm E]
  exact div_le_div_of_nonneg_right S.endpoint_energy (sq_nonneg β)

end Damping.Terminal.Approximation.Trajectory
