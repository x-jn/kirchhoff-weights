module

public import Kirchhoff.Gevrey.MovingSpectrumArcs
public import Kirchhoff.Gevrey.PhysicalBandCells
public import Kirchhoff.Gevrey.ClippingStability

@[expose] public section

/-!
# Divisor comparison at a common physical band

The cutoffs and the two integer schedules may differ. On a common old
band the same nominal list is used and the counts agree, so the pointwise
divisor estimate can be applied before summing any step errors.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.Trial Cascade.BandTransport Cascade.HalfStay
open Cascade.BandLimit (Model)
open scoped Classical

/-- Closeness for a label whose two bands lie before the truncation. -/
def BandNear (p : Route) (K : ℕ) (w : ℕ → ℕ) (T : ℕ → Transfer) (i : Label) (δ : ℝ) : Prop :=
  ∀ r, r/2 ∈ bands K i → ∀ j < w (halfMark r),
    ‖(PhysicalBand.half w T r).A j - p.A i r j‖ ≤ δ

variable {p : Route} {K L N : ℕ} {w v : ℕ → ℕ} {A B : ℕ → Transfer}
  {i : Label} {d : BandSide} {δ C D ε : ℝ}

theorem BandNear.compare (ha : BandNear p K w A i δ) (hb : BandNear p K v B i δ)
    (hc : 0 ≤ C) (hs : ∀ x ∈ p.recorded K, Samples x δ C)
    (hw : ∀ r, r/2 ∈ bands K i → w (halfMark r) = v (halfMark r))
    (hz : Model.size K L i d = Model.size K N i d) :
    DivisorBound (PhysicalBand.band p w A K L i d) (PhysicalBand.band p v B K N i d) C := by
  have h : DivisorBound (PhysicalBand.chronological p w A K L i d)
      (PhysicalBand.chronological p v B K N i d) C := by
    rw [PhysicalBand.chronological, PhysicalBand.chronological, ← hz]
    apply DivisorBound.collect hc
    intro r hr hr'
    have hmem := Model.covered i K L d hr hr'
    have hs' := hs (p.data i r) ⟨i,r,hmem,rfl⟩
    exact hs'.arcs (H := PhysicalBand.half w A r) (G := PhysicalBand.half v B r)
      (hw r hmem) (ha r hmem) (hb r hmem)
  cases d with
  | past => exact h
  | future => exact h.reverse

theorem size_eq_of_old (hl : i.1 + K + 1 ≤ L) (hn : i.1 + K + 1 ≤ N) (d : BandSide) :
    Model.size K L i d = Model.size K N i d := by
  cases d with
  | past => rfl
  | future => simp only [Model.size, futureBand, min_eq_right hl, min_eq_right hn]

theorem positive_band (p : Route) (w : ℕ → ℕ) (A : ℕ → Transfer) (K N : ℕ) (i : Label)
    (d : BandSide) : ∀ j, 1 ≤ (PhysicalBand.band p w A K N i d).g j := by
  intro j
  cases d <;> exact PhysicalBand.g_one_collect ..

private theorem count_forward (p : Route) (w : ℕ → ℕ) (A : ℕ → Transfer) (i : Label)
    {r t : ℕ} (ht : r ≤ t) :
    (Arcs.collect (PhysicalBand.arcs p w A i) (2*r) (2*(t-r))).count =
      spanLength (offset w r) (offset w t) := by
  have hc := PhysicalBand.offset_collect p w A i r (t-r)
  rw [Nat.add_sub_of_le ht] at hc
  unfold spanLength
  omega

theorem count_old (p : Route) (w : ℕ → ℕ) (A : ℕ → Transfer)
    (hk : 0 < K) (hn : i.1 + K + 1 ≤ N) (d : BandSide) :
    (PhysicalBand.band p w A K N i d).count =
      spanLength (offset w (outer K N i d)) (offset w (endpointMark i d)) := by
  cases d with
  | past =>
    simp only [PhysicalBand.band, PhysicalBand.chronological, Model.size, Model.first, pastBand,
      Nat.card_Ico, outer, endpointMark]
    apply count_forward
    unfold introEdge
    cases i.2 <;> simp only <;> omega
  | future =>
    simp only [PhysicalBand.band, PhysicalBand.chronological, Model.size, Model.first, futureBand,
      Arcs.reverse, Nat.card_Ico, outer, endpointMark, min_eq_right hn]
    rw [show ∀ a b, spanLength a b = spanLength b a from fun a b => by
      rw [spanLength, spanLength, max_comm, min_comm]]
    apply count_forward
    unfold removeEdge
    cases i.2 <;> simp only <;> omega

theorem DivisorBound.close_inward {a b : Arcs} {o t : ℕ}
    (h : DivisorBound a b C) (ha : ∀ j, 1 ≤ a.g j) (hb : ∀ j, 1 ≤ b.g j)
    (hA : a.Bounded D) (hB : b.Bounded D) (hc : a.count = spanLength o t)
    (hf : ∀ j < a.count, a.T j = inward A o t j)
    (hg : ∀ j < b.count, b.T j = inward B o t j)
    (hp : 0 ≤ ε)
    (he : ∀ j, min o t ≤ j → j < max o t →
      ‖(A j).toContinuousLinearMap - (B j).toContinuousLinearMap‖ ≤ ε) :
    Clipping.Close (inward A o t) (inward B o t) a.g b.g (spanLength o t) D (2*ε) (C*(2*ε)) := by
  have hc' := h.count.symm.trans hc
  apply Clipping.Close.of_transfers ha hb _ _ he _ hp
  · exact mul_nonneg h.nonneg (by positivity)
  · intro r n hr
    have hn := hr.trans_eq hc.symm
    rw [PhysicalBand.scaled_segment_eq hf hn]
    exact hA r n hn
  · intro r n hr
    have hn := hr.trans_eq hc'.symm
    rw [PhysicalBand.scaled_segment_eq hg hn]
    exact hB r n hn
  · intro j hj
    have hj' := hj.trans_eq hc.symm
    have hs := h.step j hj'
    rw [hf j hj', hg j (hj.trans_eq hc'.symm)] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (Clipping.inward_diff he j hj) h.nonneg)

/-- The schedule and the physical stamps need agree only within the band.
The comparison of the two physical trial transfer lists is restricted to
the common stamp interval. -/
theorem BandNear.close (ha : BandNear p K w A i δ) (hb : BandNear p K v B i δ)
    (hc : 0 ≤ C) (hs : ∀ x ∈ p.recorded K, Samples x δ C)
    (hk : 0 < K) (hl : i.1 + K + 1 ≤ L) (hn : i.1 + K + 1 ≤ N)
    (hw : ∀ r, r/2 ∈ bands K i → w (halfMark r) = v (halfMark r))
    (ho : offset w (outer K L i d) = offset v (outer K N i d))
    (ht : offset w (endpointMark i d) = offset v (endpointMark i d))
    (hA : (PhysicalBand.band p w A K L i d).Bounded D)
    (hB : (PhysicalBand.band p v B K N i d).Bounded D)
    (hp : 0 ≤ ε) :
    let o := offset w (outer K L i d)
    let t := offset w (endpointMark i d)
    (∀ j, min o t ≤ j → j < max o t →
      ‖(A j).toContinuousLinearMap - (B j).toContinuousLinearMap‖ ≤ ε) →
    Clipping.Close (inward A o t) (inward B o t)
      (PhysicalBand.band p w A K L i d).g (PhysicalBand.band p v B K N i d).g
      (spanLength o t) D (2*ε) (C*(2*ε)) := by
  intro o t he
  have h := ha.compare hb hc hs hw (size_eq_of_old hl hn d)
  have hg := PhysicalBand.inward_band p v B K N i d
  rw [← ho, ← ht] at hg
  exact h.close_inward (positive_band p w A K L i d) (positive_band p v B K N i d) hA hB
    (count_old p w A hk hl d) (PhysicalBand.inward_band p w A K L i d) hg hp he

end Kirchhoff.Gevrey.MovingSpectrum
