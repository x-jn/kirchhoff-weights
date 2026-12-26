module

public import Unified.ForecastCenterBounds
public import Unified.StageCalendar
public import Unified.InverseAngles

@[expose] public section

/-!
# The parameter increment along the appended reference

Only a single step of the forecast trajectory is charged to the
active equation. The change of generation in the final reading
costs at most the dilation factor.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Damping.Waits Finset Forecast
open Cascade (Label)

variable {σ : Type} {p M K W : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {a R α D E V η : ℝ} {U : ℕ → ℝ} {q₀ : Parameter} (g : Start)
    {ε : Label → ℝ}

theorem stamp_elapsed (e : Fin (M+1)) (i : c.Time e) :
    c.stamp e i - c.center M ≤ c.out M + 1 + incoming c.short c.long (M+1) := by
  have hj := c.stamp_le e i
  change c.stamp e i ≤ middle c.short c.long c.out (M+1) at hj
  rw [middle_succ,edgeSteps] at hj
  exact Nat.sub_le_iff_le_add'.mpr hj

theorem motion_model_near
    (hp : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D E V η ε)
    (hc : Allowed c.short c.long W c.out)
    (e : Fin (M+1)) (i : c.Time e) :
    dist (g.param (c.out M) (c.stamp e i - c.center M)) q₀ ≤ η := by
  rw [dist_eq_norm]
  exact hp.paths.near _ (mem_Icc.mpr (hc M)) _ (c.stamp_elapsed e i)

theorem model_motion
    (hp : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D (err U R a (M/4)) V η ε)
    (hc : Allowed c.short c.long W c.out)
    (h : Ready a R α U c.short c.long K) (hD : 0 ≤ D)
    {e : Fin (M+1)} (he : e.val = M) (i i' : c.Time e) (hi : i'.val = i.val+1) :
    dist (g.param (c.out M) (c.stamp e i - c.center M))
      (g.param (c.out M) (c.stamp e i' - c.center M)) ≤
      weight a R α U c.short c.long c.out K M (c.stamp e i) * (a * drift g.b.β D) := by
  have ht := (c.stamp_mem e i).1
  rw [he] at ht
  have he' : c.stamp e i' - c.center M = c.stamp e i - c.center M + 1 := by
    rw [c.stamp_succ e hi]
    omega
  have hn : c.stamp e i - c.center M < c.out M + 1 + incoming c.short c.long (M+1) := by
    have ht' := c.stamp_elapsed e i'
    omega
  rw [he',dist_comm,dist_eq_norm]
  refine (hp.paths.step _ (mem_Icc.mpr (hc M)) _ hn).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.after ht (c.stamp_le e i)) (drift_nonneg g.b.β hD)).trans_eq
    (by ring)

end Kirchhoff.Unified.Stage.Restore.Clock
