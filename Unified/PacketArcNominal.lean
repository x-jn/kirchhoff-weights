module

public import Unified.PacketArcIdeal
public import Unified.PacketArcReturn
public import Unified.PacketArcPhysical
public import Weights.ClusterEnvelope

@[expose] public section

/-!
# Uniform old-edge perturbation bounds

Each actual input uses the same section energy and the same passive
centres and spectral corrections. Smallness is checked before
evolution. The active marked outputs need no a priori mixed bound.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc.PacketFace

open Set MeasureTheory Cascade Weights.Cluster
open Damping.Arcs (Aligned ceiling packetEntry packetEntry_ge)
open Stage.Restore (support)
open Stage.Restore.Clock.PacketSystem (offsetLimit)
open scoped Classical

variable {M : ℕ} {A : Finset Label} {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {H T τ u σ m β θ s t E E' ε : ℝ} {i l : A} {p : Packets D r}
  {Z Y : ℝ → Packets D r} {η : Label → ℝ} {x w : Modal.Mark.Chart ↥A}
  (a : PacketFace A (ceiling H) T τ u σ m l ν β p Z t)
  (c : IdealStop A H T τ u σ m β E θ i l η x)
  {y z : support M → Pair} {f : Packets D r} {R e : support M → ℝ}

private theorem tail_cost {J : Type*} [Fintype J] {L : Finset J} {x e : J → ℝ} {F : ℝ}
    (hF : 0 ≤ F) (hx : ∀ j, 0 ≤ x j) (hi : ∀ j ∉ L, x j ≤ e j + e j) :
    (∑ j ∈ Lᶜ, (F * x j)^2) ≤ 4 * F^2 * ∑ j, e j^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Lᶜ)
      (fun j _ _ => sq_nonneg (e j))) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j hj
  exact (pow_le_pow_left₀ (mul_nonneg hF (hx j))
    (mul_le_mul_of_nonneg_left (hi j (Finset.mem_compl.mp hj)) hF) 2).trans_eq (by ring)

theorem offset_le
    (hp : dissipative ν p)
    (ha : ∀ j ∈ retained M A, ∀ q, ‖p j q - central p j‖ ≤ 2*tolerance (r j))
    (h0 : Z 0 = assemble z f) (hf : f ∈ Candidate.Tube D r)
    (hz : ∀ j ∉ retained M A, ‖z j‖ ≤ e j)
    (he : ∀ j, tolerance (r j) ≤ e j) :
    ∀ v ∈ Icc 0 T, |a.signal.offset v - β| ≤ offsetLimit H T r e := by
  have hH := a.active.control.pos.le
  have hT := a.active.control.time
  intro v hv
  rw [a.offset]
  have ht := a.solves.offset a.active.control hp (width := fun j => 2*tolerance (r j))
    a.damping (fun j hj => Filter.Eventually.of_forall (ha j hj)) hv
  refine ht.trans ?_
  have hi (j) (hj : j ∈ retained M A) : ‖central (assemble z f) j‖ ≤ ceiling H := by
    rw [← h0]
    exact a.initial_bound j hj
  rw [h0]
  unfold offsetCost offsetLimit
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (retained M A))
        (fun j _ _ => (tolerance_pos (r j)).le)) (markError_nonneg hH hT hH))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => markError_le hH hT (norm_nonneg _) (hi j hj)
      (mul_nonneg zero_le_two (tolerance_pos _).le) (norm_nonneg _) (tolerance_le_one _)
      (tolerance_pos _).le le_rfl ((oscillation_bound z f j).trans
        (mul_le_mul_of_nonneg_left (hf j) zero_le_two))

  have hF := Damping.Arcs.factor_nonneg hH T
  exact tail_cost (L := retained M A) (x := fun j => ‖assemble z f j‖)
    hF (fun _ => norm_nonneg _) fun j hj => (assemble_bound z f j).trans
      (add_le_add (hz j hj) ((hf j).trans (he j)))

theorem aligned (hρ : ∀ j ∈ A, |byLabel (rate p) j - η j| ≤ ε)
    (hd : ∀ j ∈ A, byLabel (drag p) j ≤ ε)
    (hi : ‖a.signal.state 0 - c.signal.state 0‖ ≤ ε)
    (hX : ∀ v ∈ Icc 0 T, |a.signal.offset v - β| ≤ ε) :
    Aligned A T ε (byLabel (rate p)) (byLabel (drag p)) η 0
      a.signal.c c.signal.c a.signal.x a.signal.v c.signal.x c.signal.v := by
  refine ⟨(norm_nonneg _).trans hi,hρ,?_,Damping.Arcs.sample_deviation hi,?_⟩
  · intro j hj
    rw [Pi.zero_apply,sub_zero,abs_of_nonneg (a.active.damp _ hj)]
    exact hd j hj
  intro v hv
  change |a.signal.offset v - c.signal.offset v| ≤ ε
  rw [c.offset]
  exact hX v hv

def passiveRate (H T : ℝ) (A : Finset Label) (r R e : support M → ℝ) :=
  offsetRate (ceiling H) T r (4 * ∑ j ∈ (retained M A)ᶜ, R j * e j^2)

include a in
theorem passive_bound
    (hR : ∀ j, 0 ≤ R j)
    (h0 : Z 0 = assemble z f) (hf : f ∈ Candidate.Tube D r)
    (hz : ∀ j ∉ retained M A, ‖z j‖ ≤ e j)
    (he : ∀ j, tolerance (r j) ≤ e j) :
    offsetRate (ceiling H) T r (∑ j ∈ (retained M A)ᶜ, R j * ‖Z 0 j‖^2) ≤
      passiveRate H T A r R e := by
  have hH := a.active.control.pos.le
  have hT := a.active.control.time
  unfold passiveRate offsetRate
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (passivePacket_nonneg (hH.trans (packetCeiling_ge hH T)) hT))
  rw [Finset.mul_sum,h0]
  refine Finset.sum_le_sum ?_
  intro j hj
  have hu := (assemble_bound z f j).trans
    (add_le_add (hz j (Finset.mem_compl.mp hj)) ((hf j).trans (he j)))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (hR j)).trans_eq
    (by ring)


variable (b : PacketFace A (ceiling H) T τ u σ m l ν β p Y s)
  (q : IdealStop A H T τ u σ m β E θ i l η w)
  {low : support M} {δ B P : ℝ}

set_option maxHeartbeats 600000 in
theorem four (hi : i.val = low.val)
    (uz : ChartAt low i (labelIndex a.included) z x)
    (uy : ChartAt low i (labelIndex b.included) y w)
    (hθ : |θ| = 1) (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < δ) (hD : 0 ≤ P)
    (he : ε ≤ 1) (hsmall : (β+E+3)*ε ≤ δ^2/2)
    (hx : δ^2 ≤ Modal.Mark.margin β E 0 0 i x)
    (hw : δ^2 ≤ Modal.Mark.margin β E 0 0 i w)
    (hd : ∀ j, j ≠ i → ‖x j - w j‖ ≤ P)
    (hP : ∀ j ∉ retained M A, z j = y j)
    (hB : 0 ≤ B) (hz : ∀ j, ‖z j‖ ≤ B) (hy : ∀ j, ‖y j‖ ≤ B)
    (hf : f ∈ Candidate.Tube D r)
    (hroot : rootBudget B E E' (fun j => tolerance (r j)) (retained M A) z ≤ ε)
    (h0 : central (Z 0) = restored ν low θ β E' z f)
    (h₀ : central (Y 0) = restored ν low θ β E' y f)
    (hZ : Z 0 = sectionInput ν low θ β E' z f)
    (hY : Y 0 = sectionInput ν low θ β E' y f)
    (hp : dissipative ν p)
    (hR : ∀ j ∉ retained M A, ∀ᵐ q ∂ν j, |(p j q).1| ≤ R j)
    (ha : ∀ j ∈ retained M A, ∀ q, ‖p j q - central p j‖ ≤ 2*tolerance (r j))
    (hR₀ : ∀ j, 0 ≤ R j)
    (he₀ : ∀ j, tolerance (r j) ≤ e j)
    (hpass : ∀ j ∉ retained M A, ‖y j‖ ≤ e j)
    (hρ : ∀ j ∈ A, |byLabel (rate p) j - η j| ≤ ε)
    (hdr : ∀ j ∈ A, byLabel (drag p) j ≤ ε)
    (hoff : offsetLimit H T r e ≤ ε) (hr : passiveRate H T A r R e ≤ ε)
    (hs : StoppedSignal.signalSize (ceiling H) T * (packetEntry β E δ * ε) ≤ 1/2) :
    StoppedSignal.FourSignals a.signal b.signal c.signal q.signal
      (packetEntry β E δ * ε) (packetEntry β E δ * P) := by

  have hA : low ∈ retained M A := (mem_retained low).mpr (hi ▸ i.property)
  have hg := a.entry b hi uz uy hθ hβ hE hm hD he hsmall hx hw hd hP hB hz hy hf hroot h0 h₀
  have hε := le_mul_of_one_le_left ((abs_nonneg _).trans (hρ _ i.property)) (packetEntry_ge hβ hE hm)
  have hz' (j) (hj : j ∉ retained M A) : ‖restored ν low θ β E' z f j‖ ≤ e j := by
    have hn : j ≠ low := by rintro rfl; exact hj hA
    simpa only [restored,replaceV,ite_eq_right hn,hP j hj,Prod.mk.eta] using hpass j hj
  have hy' (j) (hj : j ∉ retained M A) : ‖restored ν low θ β E' y f j‖ ≤ e j := by
    have hn : j ≠ low := by rintro rfl; exact hj hA
    simpa only [restored,replaceV,ite_eq_right hn,Prod.mk.eta] using hpass j hj
  have h₁ : c.signal.state 0 = Damping.Arcs.start i θ β E x := c.initial
  have h₂ : q.signal.state 0 = Damping.Arcs.start i θ β E w := q.initial
  rw [← h₁,← h₂] at hg
  have hρ' := fun j hj => (hρ j hj).trans hε
  have hd' := fun j hj => (hdr j hj).trans hε
  refine ⟨a.aligned c hρ' hd' hg.fit ?_,b.aligned q hρ' hd' hg.fit' ?_,hg,?_,?_,hs⟩
  · exact fun v hv => (a.offset_le hp ha hZ hf hz' he₀ v hv).trans (hoff.trans hε)
  · exact fun v hv => (b.offset_le hp ha hY hf hy' he₀ v hv).trans (hoff.trans hε)
  · exact (a.fixed_section b hp hR ha hZ hY hA hf hP).mono
      ((b.passive_bound hR₀ hY hf hy' he₀).trans (hr.trans hε))
  exact fun v _ => (c.offset v).trans (q.offset v).symm

end Kirchhoff.Unified.Arc.PacketFace
