module

public import Unified.PacketArcTrial

@[expose] public section

/-!
# The restored velocity on a trial has the prescribed weak sign

The reserve pays for the cost of the unmarked tube before adding
the square of the mean velocity. Thus the square root dominates
the whole mean. No endpoint equation is required here.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {X : Type*} [TopologicalSpace X]
    {z : X → c.Path} {k : X → ℕ → Packets D r → ℝ}
    {L : ℕ → support M → ℝ} {H B C : ℝ} {i : ℕ}

private theorem oriented_root {θ E m b : ℝ} (hθ : |θ| = 1) (hb : b ≤ E) :
    0 ≤ θ * lowRoot θ E m b := by
  have he := lowRoot_shift (θ := θ) (by rw [← sq_abs,hθ,one_pow]) E m b
  have hm : θ*m ≤ Real.sqrt (E-b+m^2) := by
    apply (le_abs_self _).trans
    rw [abs_mul,hθ,one_mul,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sub_nonneg.mpr hb))
  rw [mul_add] at he
  linarith only [he,hm]

theorem Trials.start_sign (q : g.Trials z k L H B C) (x : X) (hi : i < c.N) :
    0 ≤ g.θ i * (g.point (z x) (k x) i (c.marked g.start i)).2 := by
  have m := q.window x
  have hr := q.reserve x i hi
  have he := c.packet_reserve ν g.start g.β (z x) (k x) hi.le
  have hm : 0 ≤ c.margin g.β (z x) i :=
    (mul_nonneg (energyFactor_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => (tolerance_pos _).le)).trans hr
  have h0 := he.trans_le ((sub_le_self _ hm).trans (m.energy i hi))
  have hf : ∀ j, ‖g.error (z x) (k x) i j‖ ≤ tolerance (r j) := q.inside x i hi.le
  have hc := (m.profile i hi).tube_energy h0 (m.unit i hi) hf (by
    rw [initialBudget_replaceV _ (m.active i hi)]
    exact m.small i hi)
  simp only [point,Candidate.state,restored,replaceV,ite_true,sectionVelocity]
  refine oriented_root (q.sign _ hi.le) ?_
  exact ((sub_le_iff_le_add.mp (abs_le.mp hc).2).trans
    (by change _ ≤ c.energyAt (z x) i; rw [he]; linarith only [hr]))

theorem Trials.start_mark (q : g.Trials z k L H B C) (x : X) (hi : i < c.N) :
    let Z := g.arc (z x) (k x) i
    byLabel (position Z) (c.omitted i) 0 = 0 ∧
      0 ≤ g.θ i * byLabel (Weights.Cluster.velocity Z) (c.omitted i) 0 := by
  dsimp only
  rw [← c.marked_val g.start hi.le,byLabel_apply,byLabel_apply,position,
    Weights.Cluster.velocity,g.initialPoint]
  refine ⟨?_,q.start_sign x hi⟩
  exact (congrArg Prod.fst (congrFun (g.trimmed (z x) (k x) hi.le)
    (c.marked g.start i))).trans (congrArg Prod.fst (c.packetPath_zero g.start (z x) (k x) hi.le))

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
