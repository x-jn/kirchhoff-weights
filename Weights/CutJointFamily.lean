module

public import Weights.CutOpenModal
public import Weights.CutJointTimes

@[expose] public section

/-!
# Stability of the two-ended passive test along a continued family

On the past end the samples run backwards, while the matrices are always
computed in positive physical time. This keeps the two limiting matrices
equal to the marked forward monodromies on the prescribed sections.
-/

noncomputable section

namespace Kirchhoff.Weights.CutJoint

open Kirchhoff.Weights.CutOpen Filter Topology Modal Modal.Mark Hyperbolic Cascade BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {μ C K ρ : ℝ} {A : Type*} [TopologicalSpace A] {h : A}
    {Q : A → Cut.Base ι} {x : A → ℤ →ᵇ Coords r}
    {l u : Coords r}

private def step (B : Branch r r) (p : Params r) (s : ℝ) : Op :=
  passiveTransfer p.1.1.1 p.1.2 (start p) s (B.time p)

private theorem step_limit {X : Type*} {s : Filter X} {w : X → Params r} {R : X → ℝ}
    {p : Params r} {B : Branch r r} (hp : p ∈ B.source)
    (hw : Tendsto w s (𝓝 p)) (hr : Tendsto R s (𝓝 ρ)) :
    Tendsto (fun i => step B (w i) (R i)) s (𝓝 (step B p ρ)) := by
  have hu := (contDiffAt_start (B.valid hp)).continuousAt.tendsto.comp hw
  have ht := (B.contDiffAt_time hp).continuousAt.tendsto.comp hw
  exact transfer_limit hw.fst_nhds.fst_nhds.fst_nhds hw.fst_nhds.snd_nhds hu hr ht

private theorem left_advance {p : Cut.Base ι} {z : ℤ →ᵇ Coords r}
    (ho : b.Orbit p z) (ρ : ℝ) (n : ℕ) (v : Plane) :
    step b.left (p,Cut.pastCoords z (n + 1)) ρ
      (passiveTransfer p.1.1 p.2 (start (p,z 0)) ρ (b.leftTimes p z (n + 1)) v) =
    passiveTransfer p.1.1 p.2 (start (p,z 0)) ρ (b.leftTimes p z n) v := by
  have ht : b.leftTimes p z (n + 1) + b.left.time (p,Cut.pastCoords z (n + 1)) =
      b.leftTimes p z n := by
    rw [Cut.leftTimes, Branch.backwardTimes_step, sub_add_cancel]
  have he := passiveTransfer_add p.1.1 p.2 (start (p,z 0)) ρ (b.leftTimes p z (n + 1))
    (b.left.time (p,Cut.pastCoords z (n + 1)))
  rw [ht, ho.left_flow] at he
  rw [he]
  rfl

private theorem right_advance {p : Cut.Base ι} {z : ℤ →ᵇ Coords r}
    (ho : b.Orbit p z) (ρ : ℝ) (n : ℕ) (v : Plane) :
    step b.right (p,b.futureCoords z n) ρ
      (passiveTransfer p.1.1 p.2 (start (p,z 0)) ρ (b.rightTimes p z n) v) =
    passiveTransfer p.1.1 p.2 (start (p,z 0)) ρ (b.rightTimes p z (n + 1)) v := by
  have he := passiveTransfer_add p.1.1 p.2 (start (p,z 0)) ρ (b.rightTimes p z n)
    (b.right.time (p,b.futureCoords z n))
  rw [← show b.rightTimes p z (n + 1) = b.rightTimes p z n + b.right.time (p,b.futureCoords z n)
      from b.right.forwardTimes_step p _ _ n, ho.right_flow] at he
  rw [he]
  rfl

private theorem shift {X : Type*} {s : Filter X} :
    Tendsto (fun p : X × ℕ => (p.1, p.2 + 1)) (s ×ˢ atTop) (s ×ˢ atTop) :=
  tendsto_fst.prodMk ((tendsto_add_atTop_nat 1).comp tendsto_snd)

private theorem left_tail (hQ : ContinuousAt Q h) (hx : ContinuousAt x h)
    (ho : ∀ᶠ f in 𝓝 h, b.Orbit (Q f) (x f))
    (hc : b.Continued μ C K (Q h) (x h) l u) (hμ : 0 < μ)
    (ht : 2 < |tr (passiveTransfer (Q h).1.1 (Q h).2 (start (Q h,l)) ρ
      (b.time 0 (Q h,l)))|) :
    Tail (fun a : A × ℝ => fun n =>
      passiveTransfer (Q a.1).1.1 (Q a.1).2 (start (Q a.1,x a.1 0)) a.2
        (b.leftTimes (Q a.1) (x a.1) n)) (h,ρ) := by
  let s : Filter ((A × ℝ) × ℕ) := 𝓝 (h,ρ) ×ˢ atTop
  have hh : Tendsto (fun p => p.1.1) s (𝓝 h) := tendsto_fst.fst_nhds
  have hr : Tendsto (fun p => p.1.2) s (𝓝 ρ) := tendsto_fst.snd_nhds
  have hw := CutJoint.past_joint hQ hx hh (n := Prod.snd) tendsto_snd hμ hc.geometric
  have ha := step_limit (B := b.left) hc.first.mem.1 hw hr
  refine tail_of_limit (ha.comp shift) ha ht ?_
  filter_upwards [hh.eventually ho] with p hp
  exact ⟨passiveTransfer_area _ _ _ _ _, fun v =>
    Or.inr ⟨left_advance hp _ (p.2 + 1) v, left_advance hp _ p.2 v⟩⟩

private theorem right_tail (hQ : ContinuousAt Q h) (hx : ContinuousAt x h)
    (ho : ∀ᶠ f in 𝓝 h, b.Orbit (Q f) (x f))
    (hc : b.Continued μ C K (Q h) (x h) l u) (hμ : 0 < μ)
    (ht : 2 < |tr (passiveTransfer (Q h).1.1 (Q h).2 (start (b.target (Q h,u))) ρ
      (b.time 2 (Q h,u)))|) :
    Tail (fun a : A × ℝ => fun n =>
      passiveTransfer (Q a.1).1.1 (Q a.1).2 (start (Q a.1,x a.1 0)) a.2
        (b.rightTimes (Q a.1) (x a.1) n)) (h,ρ) := by
  let s : Filter ((A × ℝ) × ℕ) := 𝓝 (h,ρ) ×ˢ atTop
  have hh : Tendsto (fun p => p.1.1) s (𝓝 h) := tendsto_fst.fst_nhds
  have hr : Tendsto (fun p => p.1.2) s (𝓝 ρ) := tendsto_fst.snd_nhds
  have hw := CutJoint.future_joint b hQ hx hh (n := Prod.snd) tendsto_snd hμ hc.geometric
  have ha := step_limit (B := b.right) hc.last.mem.1 hw hr
  refine tail_of_limit ha (ha.comp shift) ht ?_
  filter_upwards [hh.eventually ho] with p hp
  exact ⟨passiveTransfer_area _ _ _ _ _, fun v =>
    Or.inl ⟨right_advance hp _ p.2 v, right_advance hp _ (p.2 + 1) v⟩⟩

set_option maxHeartbeats 500000 in
/-- Joint openness in stiffness, energy, active frequencies and passive frequency.
No rates for neighboring heteroclinics enter the proof. -/
theorem family (hQ : ContinuousAt Q h) (hx : ContinuousAt x h)
    (ho : ∀ᶠ f in 𝓝 h, b.Orbit (Q f) (x f))
    (hc : b.Continued μ C K (Q h) (x h) l u) (hμ : 0 < μ)
    (ht : 2 < |tr (passiveTransfer (Q h).1.1 (Q h).2 (start (Q h,l)) ρ
      (b.time 0 (Q h,l)))|)
    (hu : 2 < |tr (passiveTransfer (Q h).1.1 (Q h).2 (start (b.target (Q h,u))) ρ
      (b.time 2 (Q h,u)))|)
    (hn : NoPassiveDecay (Q h).1.1 (Q h).2 (start (Q h,x h 0)) ρ) :
    ∀ᶠ a : A × ℝ in 𝓝 (h,ρ),
      NoPassiveDecay (Q a.1).1.1 (Q a.1).2 (start (Q a.1,x a.1 0)) a.2 := by
  have hp := (hc.toOrbit.past_returns hc.first hμ hc.geometric.past).past hc.first.periodic_left
  have hf := (hc.toOrbit.future_returns hc.last hμ hc.geometric.future).future
  have hQ' : ContinuousAt (fun a : A × ℝ => Q a.1) (h,ρ) :=
    hQ.comp' (f := Prod.fst) (x := (h,ρ)) continuousAt_fst
  exact moving_modal_persists (ι := ι) (X := A × ℝ) (a := (h,ρ))
    (B := fun a => (Q a.1).1.1) (H := fun a => (Q a.1).2) (P := Prod.snd)
    (Z := fun a => start (Q a.1,x a.1 0))
    (L := fun a => b.leftTimes (Q a.1) (x a.1))
    (R := fun a => b.rightTimes (Q a.1) (x a.1))
    hn hQ'.fst.fst hQ'.snd ((CutJoint.initial_at hQ hx hc.toOrbit).comp' (f := Prod.fst) (x := (h,ρ)) continuousAt_fst) continuousAt_snd
    (fun n => (CutJoint.left_at hQ hx hc.toOrbit n).comp' (f := Prod.fst) (x := (h,ρ)) continuousAt_fst)
    (fun n => (CutJoint.right_at hQ hx hc.toOrbit n).comp' (f := Prod.fst) (x := (h,ρ)) continuousAt_fst)
    (hp.atBot hc.first.mem.2) (hf.atTop hc.last.mem.2) hp.gaps hf.gaps
    (left_tail hQ hx ho hc hμ ht) (right_tail hQ hx ho hc hμ hu)

end Kirchhoff.Weights.CutJoint
