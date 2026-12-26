module

public import Unified.BootstrapPrefix
public import Unified.RestoreClock
public import Unified.ForecastPath

@[expose] public section

/-!
# The parameter drift in an arbitrary trial

An actual path and a forecast can have different parameters at a
middle. Only differences along a single edge enter these estimates.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Restore Weights.Inverse Damping.Waits

variable {σ : Type} {p M W K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α V L H C d v η : ℝ} {U : ℕ → ℝ}
    {q qhat : Parameters c.m (ℝ × ℝ)}

theorem drift_from_model (hr : Ready a R α U c.short c.long K)
    (hL : 0 ≤ L) (hmodel : EdgeDrift qhat (pureWeight c.m a R U c.short c.long c.out) V)
    (hshift : ∀ e (i : c.Time e), dist (qhat e i) (q e i) ≤
      weight a R α U c.short c.long c.out K M (c.stamp e i) * L) :
    EdgeDrift q (pureWeight c.m a R U c.short c.long c.out) (V+4*L) := by
  intro e i j hij
  let r := radius a R U c.short c.long c.out
  have hs (k : c.Time e) : dist (qhat e k) (q e k) ≤ 2*r (c.stamp e k)*L :=
    (hshift e k).trans (mul_le_mul_of_nonneg_right (hr.weight_le (c.stamp_le e k)) hL)
  have ht : r (c.stamp e j) ≤ r (c.stamp e i) :=
    hr.radius_anti _ (by rw [c.stamp_succ e hij]; exact Nat.le_succ _)
  have hj := (hs j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) hL)
  have hi := (dist_comm ..).trans_le (hs i)
  exact ((dist_triangle _ (qhat e i) _).trans
    (add_le_add hi ((dist_triangle _ (qhat e j) _).trans
      (add_le_add (hmodel e i j hij) hj)))).trans_eq
    (by unfold r pureWeight Clock.stamp; ring)

/-- The old edges are kept verbatim. The drift on the new one comes
from the prediction valid on the entire integer window. -/
theorem model_drift (hw : Schedule a R U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hold : EdgeDrift
      (m := prior c.m.kind c.short c.long c.out) (fun e => qhat e.castSucc)
      (pureWeight (prior c.m.kind c.short c.long c.out) a R U c.short c.long c.out) V)
    {q₀ : Forecast.Parameter} {common : ℕ → Forecast.Parameter}
    {candidate : ℕ → ℕ → Forecast.Parameter}
    (hn : Forecast.Window (incoming c.short c.long M) W (incoming c.short c.long (M+1))
      q₀ (d * err U R a (M/4)) v η common candidate)
    (he : ∀ i : c.Time (Fin.last M), qhat (Fin.last M) i =
      candidate (c.out M) (c.stamp (Fin.last M) i - c.center M)) :
    EdgeDrift qhat (pureWeight c.m a R U c.short c.long c.out) (max V d) := by
  intro e
  induction e using Fin.lastCases with
  | cast e =>
    intro i j hij
    have ho := hold e i j hij
    unfold pureWeight at ho
    rw [old_node] at ho
    exact ho.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (hw.radius_pos ..).le)
  | last =>
    intro i j hij
    let e := Fin.last M
    have hs : c.center M ≤ c.stamp e i := (c.stamp_mem e i).1
    have ht : c.stamp e i < c.center (M+1) := c.stamp_lt hij
    have hl : c.stamp e i - c.center M <
        c.out M + 1 + incoming c.short c.long (M+1) := by
      rw [show c.center (M+1) = _ from c.center_succ (Fin.last M)] at ht
      change c.stamp e i < c.center M + (c.out M + 1 + incoming c.short c.long (M+1)) at ht
      omega
    have hs' : c.stamp e j - c.center M = c.stamp e i - c.center M + 1 := by
      rw [c.stamp_succ e hij]
      omega
    have hr : radius a R U c.short c.long c.out (c.stamp e i) = err U R a (M/4) := by
      rw [radius,nodeGen_of_edge c.short c.long c.out (m := M) hs ht]
    rw [he,he,hs',dist_comm,dist_eq_norm]
    change _ ≤ radius a R U c.short c.long c.out (c.stamp e i) * max V d
    rw [hr,mul_comm]
    exact (hn.step _ (Finset.mem_Icc.mpr (hp M)) _ hl).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (hw.errpos _).le)

end Kirchhoff.Unified.Stage.Bootstrap
