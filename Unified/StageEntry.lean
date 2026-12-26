module

public import Unified.TrialBridge
public import Unified.RestoreRun
public import Unified.StageLossDistance

@[expose] public section

/-!
# Initial data measured in the actual signed forecast box

The low pair is restored from the energy. Every remaining active
reading is governed by the spatial weight. Every passive reading
has two bounds, including the endpoints shared with active arcs.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Directions Damping.Arcs Damping.Waits Finset
open Weights.Inverse

variable {σ : Type} {p M K s : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {g : Forecast.Start} {X : Label → ℕ → Pair}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair}
    {a R α μ β A J E : ℝ} {V ε loss : ℕ → ℝ} {ω δ : Label → ℝ}
    {t : (c.forecastBox g X φ a R α μ A J E V K loss).box} {r : Run}
    (h : c.Launched a R β ω δ ε t.val r)

include h

theorem Launched.marked (hs : s < c.N) :
    (r.x s (c.omitted s) 0, r.v s (c.omitted s) 0) =
      (0, ε s * Real.sqrt (c.margin β t.val s)) :=
  ((h s hs).2 _ (c.low_mem_of_step hs).1).trans (c.state_low β ε t.val s)

theorem Launched.prefix_chart (hr : Ready a R α V c.short c.long K) (hJ : 0 ≤ J)
    (hs : s < c.center M) (l : Label) (hl : l ∈ (activeAt (c.owner s)).erase (c.omitted s)) :
    ‖(r.x s l 0,r.v s l 0) - X l s‖ ≤ J*c.trialWeight a R α V K s := by
  have hn : s < c.N := hs.trans_le (c.strict.monotone (Nat.le_succ M))
  obtain ⟨e,i,k,rfl,hk⟩ := c.locate hn
  have he : e.val < M := c.strict.lt_iff_lt.mp ((c.stamp_mem e i).1.trans_lt hs)
  rw [c.owner_eq (c.stamp_mem e i).1 (c.stamp_lt hk)] at hl
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hl
  obtain ⟨j,rfl⟩ := c.label_covers e i h₂ h₁
  rw [((h _ hn).2 _ (active_subset e.isLt h₂)).trans
    (c.state_active β ε (c.matches_box c.trial_anchored t) e i j),mul_comm J]
  have ht := t.property.1 e i j
  change ‖t.val.1 e i j - g.centerY c (c.prefixValues X) φ e i j‖ ≤
    width c.m I α (c.trialScale a R α V K) e i.val j * J at ht
  rw [g.centerY_old _ _ _ he] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hr.weight_pos ..).le
      (Cascade.UniformInverse.Profile.weight_le hr.alpha.le _ _ _)) hJ)

theorem Launched.forecast_passive {l : Label} (hs : s < c.N)
    (hl : l ∈ support (M+1) \ activeAt (c.owner s)) :
    amp (r.x s l 0) (r.v s l 0) ≤ cutoff α c.short l.1 ∧
    ‖(r.x s l 0,r.v s l 0) -
      (if s < c.center M then X l s else (g.state (c.out M) (s-c.center M)).z l)‖ ≤
      Real.sqrt (cutoff α c.short l.1) * c.trialWeight a R α V K s := by
  obtain ⟨e,i,k,rfl,hk⟩ := c.locate hs
  rw [c.owner_eq (c.stamp_mem e i).1 (c.stamp_lt hk)] at hl
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hl
  obtain ⟨b,u,_,rfl,hu,_⟩ := c.passive_step h₁ e i k hk h₂
  have hz := (h _ hs).2 _ h₁
  rw [← hu,c.state_passive β ε (c.matches_box c.trial_anchored t)] at hz
  rw [← hu,amp,hz]
  exact ⟨t.property.2.2.1.1 b u,t.property.2.2.1.2.1 b u⟩

end Kirchhoff.Unified.Stage.Restore.Clock
