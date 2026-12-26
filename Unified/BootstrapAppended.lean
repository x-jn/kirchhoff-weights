module

public import Unified.BootstrapPhysical
public import Unified.InverseShot
public import Unified.Trial

@[expose] public section

/-!
# The comparison required only on the appended edge

A pure source estimate is stronger there because the additional
term in the trial weight is nonnegative. The choice of the trial
budget is independent of the constant in the pure estimate.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors
open Restore Weights.Inverse

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α β f g B B₀ : ℝ} {b : Values p} {cuts : Cuts p σ}
    {U ε : ℕ → ℝ} {z : c.Path} {r : Restore.Run}

theorem Defect.frozen_new (h : Defect c a R α β f g B₀ b cuts U ε z r)
    (hc : Schedule a R U c.short c.long) (hB₀ : 0 ≤ B₀) (hB : B₀ ≤ B) (K : ℕ) :
    NewComparisons a f g b cuts (c.parameters β ε z) z.1 (c.activeOut r)
      (c.trialScale a R α U K) α B := by
  intro e he i j hj
  have hs : c.center M ≤ c.stamp e i :=
    (congrArg c.center he).symm.trans_le (c.stamp_mem e i).1
  have hr : radius a R U c.short c.long c.out (c.stamp e i) ≤
      c.trialScale a R α U K e i.val :=
    Damping.Extension.radius_le_weight (r := radius a R U c.short c.long c.out)
      (α := α) hs (delta_pos α c.short K M).le
  have hu := mul_le_mul hr hB hB₀ ((hc.radius_pos ..).le.trans hr)
  have hj' := h e i j hj
  refine ⟨hj'.ordinary.trans hu,?_⟩
  intro l hl
  obtain ⟨P,Q,hP,hQ,hd⟩ := hj'.exterior l hl
  exact ⟨P,Q,hP,hQ,hd.trans hu⟩

end Kirchhoff.Unified.Stage.Bootstrap
