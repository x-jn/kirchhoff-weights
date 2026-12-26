module

public import Kirchhoff.Cascade.CutFamilies

@[expose] public section

/-!
# Varying section coordinates and finite return times

Continuity into the sup norm on the full sequence makes the endpoint
limit joint in the frequencies and an unbounded return index. This
uses only the geometric rate at the nominal parameter.
-/

noncomputable section

namespace Kirchhoff.Weights.CutJoint

open Filter Topology Modal Modal.Mark Cascade BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {μ C : ℝ} {A : Type*} [TopologicalSpace A] {h : A}
    {x : A → ℤ →ᵇ Coords r} {p : A → Cut.Base ι}
    {l u : Coords r}

section Joint

variable {X : Type*} {s : Filter X} {H : X → A} {n : X → ℕ}

private theorem eval_joint {j : ℕ → ℤ} (hx : ContinuousAt x h)
    (hh : Tendsto H s (𝓝 h)) (hn : Tendsto n s atTop)
    (hμ : 0 < μ) (hc : ∀ i : ℕ, ‖x h (j i) - l‖ ≤ C * Real.exp (-μ * i)) :
    Tendsto (fun p => x (H p) (j (n p))) s (𝓝 l) := by
  have hv : Tendsto (fun p => ‖x (H p) - x h‖) s (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hx.tendsto.comp hh)
  have hd : Tendsto (fun i : ℕ => C * Real.exp (-μ * i)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-μ)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ))).const_mul C
    simpa only [← Real.exp_natCast_mul, mul_comm (-μ), mul_zero] using ht
  have hsum : Tendsto (fun p => ‖x (H p) - x h‖ + C * Real.exp (-μ * n p)) s (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using hv.add (hd.comp hn)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hsum
  exact (norm_sub_le_norm_sub_add_norm_sub _ (x h (j (n p))) _).trans
    (add_le_add ((x (H p) - x h).norm_coe_le_norm _) (hc (n p)))

theorem past_joint (hp : ContinuousAt p h) (hx : ContinuousAt x h) (hh : Tendsto H s (𝓝 h))
    (hn : Tendsto n s atTop) (hμ : 0 < μ) (hg : Cut.Geometric μ C (x h) l u) :
    Tendsto (fun t => (p (H t),Cut.pastCoords (x (H t)) (n t + 1)))
      s (𝓝 (p h,l)) :=
  (hp.tendsto.comp hh).prodMk_nhds
    (eval_joint (j := fun i => -(i:ℤ)) hx hh ((tendsto_add_atTop_nat 1).comp hn)
      hμ hg.past)

theorem future_joint (b : Cut r k) (hp : ContinuousAt p h) (hx : ContinuousAt x h) (hh : Tendsto H s (𝓝 h))
    (hn : Tendsto n s atTop) (hμ : 0 < μ) (hg : Cut.Geometric μ C (x h) l u) :
    Tendsto (fun t => (p (H t),b.futureCoords (x (H t)) (n t)))
      s (𝓝 (b.target (p h,u))) :=
  (hp.tendsto.comp hh).prodMk_nhds
    ((b.frame.symm.continuous.tendsto u).comp
      (eval_joint (j := fun i => (i:ℤ)+1) hx hh hn hμ hg.future))

end Joint

private theorem section_at (hp : ContinuousAt p h) (hx : ContinuousAt x h) (j : ℤ) :
    ContinuousAt (fun f => (p f,x f j)) h :=
  hp.prodMk
    ((continuous_eval_const j).continuousAt.comp hx)

theorem initial_at (hp : ContinuousAt p h) (hx : ContinuousAt x h) (ho : b.Orbit (p h) (x h)) :
    ContinuousAt (fun f => start (p f,x f 0)) h :=
  (contDiffAt_start (b.fly.valid ho.central_mem.1)).continuousAt.comp'
    (f := fun f => (p f,x f 0)) (section_at hp hx 0)

theorem left_at (hp : ContinuousAt p h) (hx : ContinuousAt x h) (ho : b.Orbit (p h) (x h)) (n : ℕ) :
    ContinuousAt (fun f => b.leftTimes (p f) (x f) n) h := by
  induction n with
  | zero => simpa only [Cut.leftTimes, Branch.backwardTimes, Finset.range_zero,
      Finset.sum_empty, sub_zero] using (continuousAt_const (x := h) (y := (0:ℝ)))
  | succ n ih =>
    have hc := (b.left.contDiffAt_time (ho.past_mem n).1).continuousAt
    simp only [Cut.leftTimes, Branch.backwardTimes_step]
    exact ih.sub (hc.comp' (f := fun f => (p f,Cut.pastCoords (x f) (n+1)))
      (section_at hp hx (-((n+1:ℕ):ℤ))))

theorem right_at (hp : ContinuousAt p h) (hx : ContinuousAt x h) (ho : b.Orbit (p h) (x h)) (n : ℕ) :
    ContinuousAt (fun f => b.rightTimes (p f) (x f) n) h := by
  induction n with
  | zero =>
    simp only [Cut.rightTimes, Branch.forwardTimes, Finset.range_zero, Finset.sum_empty, add_zero]
    exact (b.fly.contDiffAt_time ho.central_mem.1).continuousAt.comp'
      (f := fun f => (p f,x f 0)) (section_at hp hx 0)
  | succ n ih =>
    have hc := (b.right.contDiffAt_time (ho.future_mem n).1).continuousAt
    simp only [Cut.rightTimes, Branch.forwardTimes_step]
    exact ih.add (hc.comp' (f := fun f => b.target (p f,x f ((n:ℤ)+1)))
      (b.smooth_target.continuous.continuousAt.comp' (section_at hp hx ((n:ℤ)+1))))

end Kirchhoff.Weights.CutJoint
