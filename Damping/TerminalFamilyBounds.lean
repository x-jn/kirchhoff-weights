module

public import Damping.TerminalFamilyData
public import Damping.TerminalPrepared
public import Unified.WaitFamily

@[expose] public section

/-!
# Bounds from the stated waiting hypotheses

One fixed admissible row gives a linear bound on the damping multiplier.
For the initial envelope, the squared logarithm in the short wait
suffices for all polynomial moments. The long waits need no ratio bound.
-/

noncomputable section
open Filter

namespace Kirchhoff.Unified.Stage.WaitFamily

variable {a A θ : ℝ} {g : ℝ → ℝ} {V S H : ℝ → ℕ → ℝ}

/-- The multiplier bound is independent of the scale of the chain. -/
theorem damping_bound (w : WaitFamily a A θ g V S H) (hA : 0 < A) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ n, |g (freq n)| ≤ G * freq n := by
  obtain ⟨R,hs,hm,hr⟩ := (w.schedules.and
    (w.majorant.and (eventually_ge_atTop A⁻¹))).exists
  have hR : 1 ≤ A * R := by
    rw [← div_le_iff₀' hA, one_div]
    exact hr
  apply Damping.String.damping_bound_of_waits hR w.growth le_rfl w.nonneg hs.step
  intro j x hx h
  apply hm j x hx
  simpa only [one_mul,Damping.Waits.freq,mul_assoc] using h

end Kirchhoff.Unified.Stage.WaitFamily

namespace Damping.Terminal.Approximation.LabelBound

open Kirchhoff.Cascade Kirchhoff.Unified.Stage

variable {β E R a L A μ C : ℝ} {g : ℝ → ℝ} {Q : Approximation β E g}
  {e : Label → ℕ} {V S H : ℕ → ℝ}

theorem cap_pos (h : Q.LabelBound e R a L A μ C H) (hs : Schedule a R V S H) :
    0 < A :=
  pos_of_mul_pos_left ((Kirchhoff.freq_pos _).trans_le (h.2.1 (0,.F)).2)
    (Waits.freq_pos hs.rpos hs.apos _).le

theorem longBound (h : Q.LabelBound e R a L A μ C H) :
    Q.LongBound R a A μ C H :=
  ⟨Letter,.F,e,fun i => (h.2.1 i).2,h.2.2⟩

theorem moments_zero (h : Q.LabelBound e R a L A μ C H) (hs : Schedule a R V S H)
    (hμ : 0 < μ) (hC : 0 ≤ C) : Q.Moments (fun _ => 0) :=
  h.longBound.moments (I := fun _ => 0) hs.rpos hs.growth (h.cap_pos hs) hμ hC
    tendsto_const_nhds (fun j => (hs.log_sq j).trans (hs.upper j))
    (fun _ _ _ _ _ => by simp)

end Damping.Terminal.Approximation.LabelBound
