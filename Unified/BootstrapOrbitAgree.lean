module

public import Unified.BootstrapClock
public import Unified.RestorePassage
public import Unified.RestoreSteps
public import Damping.ArcsUnique

@[expose] public section

/-!
# Comparison of an arbitrary physical orbit with the local gate solution

Only the endpoint on the designated window is prescribed. The original
trajectory can stop earlier than the end of the comparison interval.
No estimates or uniqueness outside the physical support are required.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Damping.Arcs Set Restore

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {a R α β E A T : ℝ} {ω δ : Label → ℝ} {U ε τ w m : ℕ → ℝ}
    {z : c.Path} {r : Restore.Run} {Y : Unit → Restore.Run}

theorem Dynamics.same_step
    (h : Dynamics c a R α β E A T U ω δ ε z r)
    (ha : 0 < a) (hR : 0 < R) (hβ : 0 < β)
    (hg : ∀ s < c.N, r.D s ∈ Icc (τ s - w s) (τ s + w s))
    (hp : c.Passage a R β ω δ ε (fun _ => T) τ w m (fun _ : Unit => z) Y)
    {s : ℕ} (hs : s < c.N) :
    r.D s = (Y ()).D s ∧ Agree (support M) (r.D s) (r.x s) (r.v s)
      ((Y ()).x s) ((Y ()).v s) := by
  have hu := c.unit_pos ha hR s
  obtain ⟨x,v,_,_,_,huniq⟩ := support_exists (support M) hβ
    (fun l => ω l / c.unit a R s) (c.drag a R δ s)
    (fun l hl => div_nonneg (h.drag l hl).1 hu.le)
    (fun l => r.x s l 0) (fun l => r.v s l 0) (r.D s)
  have h₁ := huniq _ _ (fun _ _ => ⟨rfl,rfl⟩) (h.launched.restrict h.stopped hs)
  have hinit (l : Label) (hl : l ∈ support M) :
      (Y ()).x s l 0 = r.x s l 0 ∧ (Y ()).v s l 0 = r.v s l 0 :=
    Prod.mk.inj (((hp.launch () s hs).2 l hl).trans ((h.launched s hs).2 l hl).symm)
  have hs₂ := (hp.launch () s hs).1
  rw [hp.time ()] at hs₂
  have h₂ := huniq _ _ hinit (hs₂.mono (Icc_subset_Icc_right (h.time s hs)))
  have hagree : Agree (support M) (r.D s) (r.x s) (r.v s) ((Y ()).x s) ((Y ()).v s) :=
    fun t ht l hl => ⟨(h₁ t ht l hl).1.symm.trans (h₂ t ht l hl).1,
      (h₁ t ht l hl).2.symm.trans (h₂ t ht l hl).2⟩
  have ht : r.D s ∈ Icc 0 (r.D s) := right_mem_Icc.mpr (h.stopped.duration hs).1.le
  have hzero := (h.stopped.arrival ha hR h.positive hs).2.1
  exact ⟨hp.unique () hs (hg s hs) ((hagree _ ht _ (c.low_mem_of_step hs).2).1.symm.trans hzero),
    hagree⟩

theorem Dynamics.same_output
    (h : Dynamics c a R α β E A T U ω δ ε z r)
    (ha : 0 < a) (hR : 0 < R) (hβ : 0 < β)
    (hg : ∀ s < c.N, r.D s ∈ Icc (τ s - w s) (τ s + w s))
    (hp : c.Passage a R β ω δ ε (fun _ => T) τ w m (fun _ : Unit => z) Y)
    (e : Fin M) {i j : c.Time e} (hj : j.val = i.val+1) :
    c.activeOut r e i = c.activeOut (Y ()) e i := by
  let s := c.stamp e i
  have hs : s < c.N := c.source_lt e hj
  obtain ⟨heq,hagree⟩ := h.same_step ha hR hβ hg hp hs
  have ht : r.D s ∈ Icc 0 (r.D s) := right_mem_Icc.mpr (h.stopped.duration hs).1.le
  funext k
  let l := kept p c.tag e.val (side (i.val+1)) k
  have hpair := hagree _ ht l (active_subset e.isLt (kept_active p c.tag _ _ k))
  change r.endPair s l = (Y ()).endPair s l
  rw [Run.endPair,Run.endPair,← heq]
  exact Prod.ext hpair.1 hpair.2

end Kirchhoff.Unified.Stage.Bootstrap
