module

public import Unified.BootstrapEndpoint
public import Unified.RestoreSteps
public import Damping.SparseTransmission

@[expose] public section

/-!
# Quantities determined by the closed portions of the trajectories

Extending individual initial value problems does not change any
reading used by the recurrence, including the reduced transfer on
a mode outside the finite support.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Damping.Arcs Damping.Sparse Set Restore

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {a R β : ℝ} {ω δ : Label → ℝ} {ε : ℕ → ℝ}
    {z : c.Path} {r y : Restore.Run}

structure OnSegments (c : Clock σ p M) (r y : Restore.Run) : Prop where
  duration : y.D = r.D
  time : ∀ s < c.N, r.D s ∈ Icc 0 (r.T s)
  agree : ∀ s < c.N, Agree (support M) (r.D s) (r.x s) (r.v s) (y.x s) (y.v s)

namespace OnSegments

variable (h : OnSegments c r y)
include h

theorem active (e : Fin M) {i j : c.Time e} (hj : j.val = i.val+1) :
    c.activeOut r e i = c.activeOut y e i := by
  let s := c.stamp e i
  have hs : s < c.N := c.source_lt e hj
  have ht : r.D s ∈ Icc 0 (r.D s) := right_mem_Icc.mpr (h.time s hs).1
  funext k
  let l := kept p c.tag e.val (side (i.val+1)) k
  have hpair := h.agree s hs _ ht l (active_subset e.isLt (kept_active p c.tag _ _ k))
  change r.endPair s l = y.endPair s l
  rw [Run.endPair,Run.endPair,h.duration]
  exact Prod.ext hpair.1 hpair.2

omit [NeZero p] in
theorem initial (β : ℝ) {s : ℕ} (hs : s < c.N) :
    energy (support M) β (r.x s) (r.v s) 0 = energy (support M) β (y.x s) (y.v s) 0 := by
  have hh := h.agree s hs 0 (left_mem_Icc.mpr (h.time s hs).1)
  unfold energy mass
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl (fun i hi => by rw [(hh i hi).2]))
    (congrArg (potential β) (Finset.sum_congr rfl (fun i hi => by rw [(hh i hi).1])))

omit [NeZero p] in
theorem cost (a R : ℝ) (δ : Label → ℝ) {s : ℕ} (hs : s < c.N) :
    c.cost a R δ r s = c.cost a R δ y s := by
  unfold Clock.cost loss
  rw [h.duration]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (h.time s hs).1] at ht
  unfold rate
  exact congrArg ((4:ℝ) * ·) (Finset.sum_congr rfl
    (fun i hi => by rw [(h.agree s hs t ht i hi).2]))

theorem reduced (hl : c.Launched a R β ω δ ε z r)
    (hl' : c.Launched a R β ω δ ε z y) (ht : c.Stopped a R ω ε y) :
    c.reduced a R β ω δ r = c.reduced a R β ω δ y := by
  funext l s
  by_cases hs : s < c.N
  · have hc : ContinuousOn (stiffness (support M) β (r.x s)) (Icc 0 (r.T s)) :=
      fun _ hu => ((hl s hs).1.stiffness_hasDerivWithinAt (Finset.Subset.refl _) hu).continuousWithinAt
    have he := (h.agree s hs).curve (h.time s hs).1 β
    unfold curve at he
    rw [reduced_at_stop hl' ht l hs,Clock.reduced,ite_eq_left hs,Clock.coefficient,
      stopped_extension hc (h.time s hs),h.duration,he]
  simp [Clock.reduced,hs]

theorem equations (heq : c.Equations a R β ω δ z r)
    (he : c.reduced a R β ω δ r = c.reduced a R β ω δ y) :
    c.Equations a R β ω δ z y := by
  refine ⟨heq.agrees,?_,?_,?_⟩
  · intro e i j hj
    exact (heq.active e i j hj).trans (h.active e hj)
  · intro b u v huv
    have hp := heq.passive b u v huv
    unfold Clock.transfer Clock.exponentAt at hp ⊢
    rw [he] at hp
    rw [h.duration]
    exact hp
  intro n
  rw [← h.cost a R δ n.isLt]
  exact heq.account n

end OnSegments
end Kirchhoff.Unified.Stage.Bootstrap
