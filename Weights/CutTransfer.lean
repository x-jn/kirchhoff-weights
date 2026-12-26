module

public import Weights.CutTransferSamples
public import Weights.CutJointUse
public import Weights.CutBlock

@[expose] public section

/-!
# Passive transfers on the physical reference box

The parameter ball is unchanged when the frequency interval grows.
All three types of steps, both limiting periods and both tails have
one common bound on each such interval.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Set Metric Modal Modal.Mark Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly Coupled

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P} {δ D : ℝ}

def stepMatrix (X : Four m P) (r : Fin 4) (i : ℤ) (s : Parameters) (ρ : ℝ) :=
  matrixStep (P r).b (X r).x i (input a f g r s,ρ)

theorem Room.read_period (H : Room X δ D)
    (r : Fin 4) (d : Bool) {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ) (ρ : ℝ) :
    let p := input a f g r (q,z)
    let h := nominalRates a f g r
    Reference.periodMatrix (m := m) (P := P r) (h := h) d (p,ρ) =
      Directions.ofPairOp (matrix m P r d (q,z) ρ) := by
  intro p h
  have hp := closedBall_subset_closedBall (half_le_self (X r).radius.le) (H.inside r _ hq _ hz)
  obtain ⟨hs,ht,hL,hR⟩ := (X r).identified p hp
  cases d
  · change Directions.ofPairOp (passiveTransfer p.1.1 p.2 (start (p,m.left (P r) h p)) ρ
      ((P r).b.time 0 (p,m.left (P r) h p))) = _
    rw [hs,hL]
    rfl
  · change Directions.ofPairOp (passiveTransfer p.1.1 p.2
      (start ((P r).b.target (p,m.right (P r) h p))) ρ
      ((P r).b.time 2 (p,m.right (P r) h p))) = _
    rw [ht,hR]
    rfl

/-- Outside the supported internal slot, the return derivative is
precisely the passive transfer at that active frequency. -/
theorem JointRoom.external_table (H : JointRoom X δ D)
    (r : Fin 4) (d : Bool) {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ)
    (i : Cut.S (pair r d 0))
    (hi : i ≠ unmarkedEmbedding (pair r d) 0 Trial.planarInternal) :
    let p := input a f g r (q,z)
    m.table a r (nominalRates a f g r) d p i = matrix m P r d (q,z) (p.2 i) := by
  intro p
  let h := nominalRates a f g r
  let k := anchor a r (pair r) d h
  let w := normalized a r (pair r) d p
  let Y := m.state k w
  let t := m.period k w
  have hm := (H.marks q hq z hz r d).2.2.1
  have hy : start (m.support a r h d p) = Y := lift_read hm.section_mem
  have ht : (B (phase d r)).time (m.support a r h d p) = t := hm.time
  rw [MovingMarks.table,Branch.modalBlock,ite_eq_right hi,ht,hy,matrix]
  dsimp only
  rw [MovingMarks.pointAt,passiveTransfer_lift (pair r d) (Cut.endpoint_edge r (pair r) p.2 d),
    passiveTransfer_reflect ((P r).signs d)]
  let A := a ^ offset d r
  let u := endpoint d (Cut.edge r (pair r) p.2)
  change passiveTransfer p.1.1 (A⁻¹ • u) Y (p.2 i / A) t =
    passiveTransfer p.1.1 u Y (p.2 i) (t / A)
  rw [← inv_mul_eq_div,passiveTransfer_dilate,inv_mul_eq_div]

theorem Room.native_transfer (H : Room X δ D) (L : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ r, (X r).TransferBounds L δ C :=
  eventually_all.mpr fun r => (X r).transfer_bounds L (H.rates r)

/-- The exponent uses the actual distance in return index from zero.
The change estimate includes the middle flight at index zero. -/
theorem Room.transfer_estimates (H : Room X δ D) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ r, ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
      ∀ ρ ∈ Icc 0 L,
      (∀ d n, 0 < n →
        ‖stepMatrix X r (Reference.index d n) (q,z) ρ -
          Directions.ofPairOp (matrix m P r d (q,z) ρ)‖ ≤ C * ρ * Real.exp (-δ*n)) ∧
      ∀ q' ∈ closedBall (β,E) δ,
        (∀ i, ‖stepMatrix X r i (q,z) ρ - stepMatrix X r i (q',z) ρ‖ ≤ C * ρ * ‖q-q'‖) ∧
        ∀ d, ‖Directions.ofPairOp (matrix m P r d (q,z) ρ) -
          Directions.ofPairOp (matrix m P r d (q',z) ρ)‖ ≤ C * ρ * ‖q-q'‖ := by
  obtain ⟨C,hC,h⟩ := ((eventually_gt_atTop 0).and (H.native_transfer L)).exists
  refine ⟨C,hC,?_⟩
  intro r q hq z hz ρ hρ
  have hp := closedBall_subset_closedBall (half_le_self (X r).radius.le) (H.inside r q hq z hz)
  constructor
  · intro d n hn
    rw [← H.read_period r d hq hz ρ]
    exact (h r).approach _ hp ρ hρ d n hn
  intro q' hq'
  have hp' := closedBall_subset_closedBall (half_le_self (X r).radius.le) (H.inside r q' hq' z hz)
  have he : ‖input a f g r (q,z) - input a f g r (q',z)‖ = ‖q-q'‖ := by
    rw [Prod.norm_def]
    change max ‖q-q'‖ ‖CutReference.rates a f g r z - CutReference.rates a f g r z‖ = _
    rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
  rw [← he]
  refine ⟨(h r).visits _ hp _ hp' ρ hρ,?_⟩
  intro d
  rw [← H.read_period r d hq hz ρ, ← H.read_period r d hq' hz ρ]
  exact (h r).periods _ hp _ hp' ρ hρ d

end Kirchhoff.Weights.CutReference
