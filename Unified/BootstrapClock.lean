module

public import Unified.BootstrapWindow
public import Unified.BootstrapRestore

@[expose] public section

/-!
# The energy and switch estimates for a physical solution

The time and frequency bounds are fixed before the coarse radius, the
stage and the choice of the integer waits. The absolute frequency bound
is relative to the frequency scale of the label. The loss estimate uses
the generation of the source of each arc.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Damping.Arcs Restore Filter

def control (a β E A : ℝ) := a + β + β⁻¹ + |E| + A*a + (A*a)^2
def costFactor (a β E A T : ℝ) := 4 * ceiling (control a β E A) * T
def variation (a β E A T : ℝ) :=
  ((control a β E A)^2 + driftFactor (control a β E A)) * T

variable {a R α β E A T η : ℝ} {W : ℕ}
    {U S₀ H₀ : ℕ → ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem control_pos (ha : 0 < a) (hβ : 0 < β) (hA : 0 ≤ A) (E : ℝ) :
    0 < control a β E A := by unfold control; positivity

theorem costFactor_nonneg (ha : 0 < a) (hβ : 0 < β) (hA : 0 ≤ A) (hT : 0 ≤ T) (E : ℝ) :
    0 ≤ costFactor a β E A T := by
  have h := control_pos ha hβ hA E
  unfold costFactor ceiling
  positivity

structure PhysicalScale (a R α β E A T η : ℝ) (W : ℕ) (U S₀ H₀ : ℕ → ℝ) : Prop
    extends Schedule a R U S₀ H₀ where
  beta : 0 < β
  coefficient : 0 ≤ A
  large : A ≤ R
  sum : total a R U H₀ ≤ 1
  moment : SmallMoment a R α (control a β E A) T S₀
  near : closeToBase Label a R α β E (costFactor a β E A T) (min η 1) U S₀ H₀ W

theorem physical_scales (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hβ : 0 < β)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hη : 0 < η) (E : ℝ) (W : ℕ) :
    ∀ᶠ R : ℝ in atTop, PhysicalScale a R α β E A T η W (𝒰 R) (𝒮 R) (ℋ R) := by
  have ha := zero_lt_one.trans h.growth
  filter_upwards [h.schedules,eventually_ge_atTop A,
    h.total_tendsto.eventually_le_const zero_lt_one,
    small_moment h hα (control_pos ha hβ hA E) T,
    parameters_close Label h hα hβ.le E (costFactor_nonneg ha hβ hA hT E)
      (lt_min hη zero_lt_one) W] with R hs hR ht hm hn
  exact ⟨hs,hβ,hA,hR,ht,hm,hn⟩

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {ω δ : Label → ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Restore.Run}

/-- The local trajectories, actual stopping times, passive cutoff and
initial energy. The matching equations include passive transport. -/
structure Dynamics (c : Clock σ p M) (a R α β E A T : ℝ) (U : ℕ → ℝ)
    (ω δ : Label → ℝ) (ε : ℕ → ℝ) (z : c.Path) (r : Restore.Run) : Prop where
  equations : c.Equations a R β ω δ z r
  launched : c.Launched a R β ω δ ε z r
  stopped : c.Stopped a R ω ε r
  small : c.Small α z
  positive : ∀ l ∈ support M, 0 < ω l
  signs : |ε 0| = 1
  margin : 0 ≤ c.margin β z 0
  initial : z.2.2 0 = E
  time : ∀ s < c.N, r.D s ≤ T
  freq : ∀ l ∈ support M, |ω l| ≤ A * Damping.Waits.freq R a l.1
  drag : ∀ l ∈ support M, 0 ≤ δ l ∧ δ l ≤ |ω l| ∧ δ l ≤ U l.1

theorem Dynamics.controls (h : Dynamics c a R α β E A T U ω δ ε z r)
    (hs : PhysicalScale a R α β E A T η W U c.short c.long) :
    c.Controls a R β (control a β E A) U ω δ r := by
  have ha := hs.apos
  have hβ := hs.beta
  have hA := hs.coefficient
  have h₀ := inv_pos.mpr hβ
  have ha' := mul_nonneg hA ha.le
  have he := abs_nonneg E
  have h₂ := sq_nonneg (A*a)
  refine h.equations.controls h.launched h.stopped hs.toSchedule h.small
    h.positive h.signs h.margin h.initial h.time hs.sum hβ ?_ ?_ ?_ ?_
    hA hs.large ?_ ?_ h.freq h.drag hs.moment
  · unfold control; linarith
  · rw [← div_le_iff₀ hβ,one_div]
    unfold control; linarith
  · exact (le_abs_self E).trans (by unfold control; linarith)
  · unfold control; linarith
  · unfold control; linarith
  · unfold control; linarith

theorem Dynamics.estimates (h : Dynamics c a R α β E A T U ω δ ε z r)
    (hs : PhysicalScale a R α β E A T η W U c.short c.long)
    (hp : Allowed c.short c.long W c.out) :
    let q := c.parameters β ε z
    Observed Label q a R α β E (costFactor a β E A T) U c.short c.long c.out ∧
    (∀ e i, q e i ∈ Metric.closedBall (β,E) η) ∧
    RoleChange Label c.m EdgeTypes.I z.1 q (β+1) ∧
    EdgeDrift q (pureWeight c.m a R U c.short c.long c.out) (variation a β E A T) := by
  intro q
  have hc := h.controls hs
  have ho := h.equations.observed h.launched h.stopped hs.toSchedule h.positive h.signs
    h.margin h.initial h.small (hc.cost_le h.time)
  have hn := ho.close hs.near hp c.fits
  refine ⟨ho,fun e i => Metric.mem_closedBall.mpr ((hn e i).trans (min_le_left ..)),
    c.roles ε h.equations.agrees hs.beta.le ?_,h.equations.edge_drift
      h.launched h.stopped hs.toSchedule h.positive h.signs h.margin h.time hc⟩
  intro e i
  have hl := (hn e i).trans (min_le_right ..)
  rw [dist_eq_norm] at hl
  have hb : |(q e i).1 - β| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (q e i-(β,E))).trans hl
  exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hb))

end Kirchhoff.Unified.Stage.Bootstrap
