module

public import Unified.StagePhysicalError
public import Unified.StageLossSampling
public import Unified.StagePassiveArc

@[expose] public section

/-!
# Comparison with the indicated periodic operator

The same coefficient and duration error used in the loss estimate
give the operator error, with the label-frequency factor and exactly
one inverse edge frequency. Neither transfer is taken past its stop.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss.New

open Cascade Cascade.Directions Damping.Arcs Damping.Waits Real

variable {M : ℕ} {U T α e a R L β γ ω C : ℝ} {V S H : ℕ → ℝ}
    {i : Label} (b : New M)

def actualMatrix (i : Label) : Op :=
  ofPairOp (Oop (b.b.tilt i) (Damping.Arcs.extend b.D b.coeff) (b.b.ρ i) b.D)

def modelMatrix (i : Label) : Op :=
  ofPairOp (Oop (b.b.tilt i) b.p.coeff (b.b.ρ i) b.p.duration)

theorem matrix (h : b.Sampling U T α S) (hv : b.Difference e)
    (hd : 0 ≤ b.b.d i) (hk : |b.b.tilt i| ≤ 1) :
    ‖b.actualMatrix i - b.modelMatrix i‖ ≤ 2 * Passive.price U T * |b.b.ρ i| * e := by
  have hc : Control b.H b.D (Damping.Arcs.extend b.D b.coeff) :=
    h.control.congr fun _ hu => extend_eq _ hu
  refine Passive.original_stops hc b.regular.control h.control.continuous_extend
    b.regular.cont hd hk h.duration b.regular.time.2 h.period h.factor_le hv.stop ?_
  intro t ht hs
  rw [extend_eq _ ht]
  exact hv.coeff t ht hs

theorem matrix_bound (h : b.Sampling U T α S) (hv : b.Difference e)
    (hd : 0 ≤ b.b.d i) (hk : |b.b.tilt i| ≤ 1)
    (hw : Schedule a R V S H) (hω : 0 < ω) (hL : ω ≤ L * Damping.Waits.freq R a i.1)
    (hρ : b.b.ρ i = ω / Damping.Waits.freq R a (M/4))
    (hC : 2 * Passive.price U T * L ≤ C) :
    ‖b.actualMatrix i - b.modelMatrix i‖ ≤
      C * Damping.Waits.freq R a i.1 * err V R a (M/4) * e := by
  have hu := (factor_nonneg h.control.pos.le _).trans h.factor_le
  have ht := h.control.pos.le.trans h.period
  have hp : 0 ≤ 2 * Passive.price U T := by unfold Passive.price; positivity
  have hf := freq_pos hw.rpos hw.apos (M/4)
  have hh : |b.b.ρ i| ≤ L * Damping.Waits.freq R a i.1 * err V R a (M/4) := by
    rw [hρ,abs_of_pos (div_pos hω hf),div_eq_mul_inv]
    exact mul_le_mul hL (clock_le_err hw.rpos hw.growth hw.one _) (inv_pos.mpr hf).le
      (hω.le.trans hL)
  refine (b.matrix h hv hd hk).trans (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans hv.stop))
  refine (mul_le_mul_of_nonneg_left hh hp).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (freq_pos hw.rpos hw.apos _).le)
    (hw.errpos _).le

end Kirchhoff.Unified.Stage.Loss.New
