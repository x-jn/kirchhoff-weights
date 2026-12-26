module

public import Weights.CutCommon

@[expose] public section

/-!
# Physical representatives of the continued references

The periods are expressed in the incident clock. Samples from the two
tails are taken on one global solution through the central section.
Their times exhaust both unbounded ends of the real line.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference.Room

open Filter Metric Modal Modal.Mark Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped Topology

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P} {δ D : ℝ}
    (H : Room X δ D) (r : Fin 4) {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ)

include H hq hz

theorem continued :
    let p := input a f g r (q,z)
    let h := nominalRates a f g r
    (P r).b.Continued (X r).μ (X r).C (X r).K p ((X r).x p)
      (m.left (P r) h p) (m.right (P r) h p) :=
  (X r).continued _ (closedBall_subset_closedBall (half_le_self (X r).radius.le) (H.inside r _ hq _ hz))

theorem periodic (d : Bool) :
    let p := input a f g r (q,z)
    let h := nominalRates a f g r
    let t := m.timeAt a r (pair r) d h p
    let Y := m.pointAt a r (pair r) (P r).v d h p
    0 < t ∧ Function.Periodic (flow q.1 p.2 Y) t := by
  have hc := H.continued r hq hz
  have hp := closedBall_subset_closedBall (half_le_self (X r).radius.le) (H.inside r _ hq _ hz)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (X r).identified _ hp
  dsimp only
  cases d
  · rw [← h₁,← h₃]
    exact ⟨hc.first.mem.2,hc.first.periodic_left⟩
  · rw [← h₂,← h₄]
    exact ⟨hc.last.mem.2,hc.last.periodic_right⟩

theorem connection :
    let p := input a f g r (q,z)
    let b := (P r).b
    let x := (X r).x p
    let Y := flow q.1 p.2 (start (p,x 0))
    (∀ i, x (i+1) = b.map (Cut.tag i) (p,x i)) ∧
    StrictAnti (b.leftTimes p x) ∧ 0 < b.rightTimes p x 0 ∧ StrictMono (b.rightTimes p x) ∧
    Tendsto (b.leftTimes p x) atTop atBot ∧ Tendsto (b.rightTimes p x) atTop atTop ∧
    (∀ n, Y (b.leftTimes p x n) = start (p,Cut.pastCoords x n)) ∧
    (∀ n, Y (b.rightTimes p x n) = start (p,b.futureCoords x n)) := by
  have hc := H.continued r hq hz
  have hp := (hc.toOrbit.past_returns hc.first (X r).rate hc.geometric.past).past hc.first.periodic_left
  have hf := (hc.toOrbit.future_returns hc.last (X r).rate hc.geometric.future).future
  obtain ⟨hl,h₀,hr⟩ := hc.toOrbit.times_ordered
  exact ⟨hc.step,hl,h₀,hr,hp.atBot hc.first.mem.2,hf.atTop hc.last.mem.2,
    hc.toOrbit.left_flow,hc.toOrbit.right_flow⟩

end Kirchhoff.Weights.CutReference.Room
