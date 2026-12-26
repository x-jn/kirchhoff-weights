module

public import Weights.CutJointTimes

@[expose] public section

/-!
# Frequency variations at fixed stiffness and energy

These specialize the joint lemmas to the slice used by the nominal chain.
-/

noncomputable section

namespace Kirchhoff.Weights.CutOpen

open Filter Topology Modal Modal.Mark Cascade BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {β E μ C : ℝ} {h : ι → ℝ} {x : (ι → ℝ) → ℤ →ᵇ Coords r}
    {l u : Coords r}

section Joint

variable {X : Type*} {s : Filter X} {H : X → ι → ℝ} {n : X → ℕ}

theorem past_joint (hx : ContinuousAt x h) (hh : Tendsto H s (𝓝 h))
    (hn : Tendsto n s atTop) (hμ : 0 < μ) (hg : Cut.Geometric μ C (x h) l u) :
    Tendsto (fun p => (Cut.params β E (H p),Cut.pastCoords (x (H p)) (n p + 1)))
      s (𝓝 (Cut.params β E h,l)) :=
  CutJoint.past_joint (p := Cut.params β E)
    (continuousAt_const.prodMk continuousAt_id) hx hh hn hμ hg

theorem future_joint (b : Cut r k) (hx : ContinuousAt x h) (hh : Tendsto H s (𝓝 h))
    (hn : Tendsto n s atTop) (hμ : 0 < μ) (hg : Cut.Geometric μ C (x h) l u) :
    Tendsto (fun p => (Cut.params β E (H p),b.futureCoords (x (H p)) (n p)))
      s (𝓝 (b.target (Cut.params β E h,u))) :=
  CutJoint.future_joint b (p := Cut.params β E)
    (continuousAt_const.prodMk continuousAt_id) hx hh hn hμ hg

end Joint

theorem initial_at (hx : ContinuousAt x h) (ho : b.Orbit (Cut.params β E h) (x h)) :
    ContinuousAt (fun f => Cut.initial β E f (x f)) h :=
  CutJoint.initial_at (p := Cut.params β E)
    (continuousAt_const.prodMk continuousAt_id) hx ho

theorem left_at (hx : ContinuousAt x h) (ho : b.Orbit (Cut.params β E h) (x h)) (n : ℕ) :
    ContinuousAt (fun f => b.leftTimes (Cut.params β E f) (x f) n) h :=
  CutJoint.left_at (p := Cut.params β E)
    (continuousAt_const.prodMk continuousAt_id) hx ho n

theorem right_at (hx : ContinuousAt x h) (ho : b.Orbit (Cut.params β E h) (x h)) (n : ℕ) :
    ContinuousAt (fun f => b.rightTimes (Cut.params β E f) (x f) n) h :=
  CutJoint.right_at (p := Cut.params β E)
    (continuousAt_const.prodMk continuousAt_id) hx ho n

end Kirchhoff.Weights.CutOpen
