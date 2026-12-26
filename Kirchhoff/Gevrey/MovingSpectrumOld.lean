module

public import Kirchhoff.Gevrey.MovingSpectrumPhysical
public import Kirchhoff.Gevrey.AlignedOld

@[expose] public section

/-!
# Old-label comparisons on a common prefix

Both transfers are physical. The common prefix only supplies indices.
In particular its shortened terminal half is never used to evaluate a
matrix or a divisor in an old band.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.Trial Cascade.BandTransport Cascade.HalfStay

variable {p : Route} {K L M N m W : ℕ} {w v u : ℕ → ℕ} {A B : ℕ → Transfer}
  {i : Label} {d : BandSide} {δ C D ε : ℝ}

private theorem stamped_step {e f j : ℕ} (hf : f ≤ 4*L)
    (hj : offset w e ≤ j) (hj' : j < offset w f) :
    ∃ s t : Node L w, Step s t ∧ stamp s = j ∧ e ≤ edge s ∧ edge s < f := by
  obtain ⟨s,t,hst,rfl⟩ := step_at (hj'.trans_le ((offset_strictMono w).monotone hf))
  refine ⟨s,t,hst,rfl,?_,?_⟩
  · have ht := (stamp_range t).2
    rw [hst.stamp_eq, ← hst.1] at ht
    exact Nat.le_of_lt_succ ((offset_strictMono w).lt_iff_lt.mp (hj.trans_lt ht))
  · exact (offset_strictMono w).lt_iff_lt.mp ((stamp_range s).1.trans_lt hj')

/-- Every stamp used in the comparison lies in a genuine return or
flight with the label passive and the mode inside the band. -/
theorem band_step (hk : 0 < K) (hl : i.1 + K + 1 ≤ L) (d : BandSide) :
    let o := offset w (outer K L i d)
    let t := offset w (endpointMark i d)
    ∀ j, min o t ≤ j → j < max o t →
      ∃ s z : Node L w, Step s z ∧ stamp s = j ∧ edge s ∈ bands K i := by
  cases d with
  | past =>
    have he : 4 * (i.1-K) ≤ introEdge i := by
      unfold introEdge
      cases i.2 <;> simp only <;> omega
    have hf : introEdge i ≤ 4*L := (Nat.sub_le _ _).trans (by omega)
    have hs := (offset_strictMono w).monotone he
    simp only [outer,endpointMark,min_eq_left hs,max_eq_right hs]
    intro j hj hj'
    obtain ⟨s,t,hst,heq,hs₁,hs₂⟩ := stamped_step hf hj hj'
    exact ⟨s,t,hst,heq,Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hs₁,hs₂⟩)⟩
  | future =>
    have he : removeEdge i + 1 ≤ 4 * (i.1+K+1) := by
      unfold removeEdge
      cases i.2 <;> simp only <;> omega
    have hf : 4 * (i.1+K+1) ≤ 4*L := by omega
    have hs := (offset_strictMono w).monotone he
    simp only [outer,endpointMark,min_eq_right hl,min_eq_right hs,max_eq_left hs]
    intro j hj hj'
    obtain ⟨s,t,hst,heq,hs₁,hs₂⟩ := stamped_step hf hj hj'
    refine ⟨s,t,hst,heq,Finset.mem_union_right _ ?_⟩
    rw [futureBand, Finset.mem_Ico, min_self]
    exact ⟨hs₁,hs₂⟩

variable (P : Aligned.Plan m W L M w v) (Q : Aligned.Plan m W L N w u)

theorem BandNear.aligned_close (ha : BandNear p K v A i δ) (hb : BandNear p K u B i δ)
    (hc : 0 ≤ C) (hs : ∀ x ∈ p.recorded K, Samples x δ C)
    (hk : 0 < K) (hi : Aligned.Old m K i)
    (hA : (PhysicalBand.band p v A K M i d).Bounded D)
    (hB : (PhysicalBand.band p u B K N i d).Bounded D)
    (hp : 0 ≤ ε)
    (he : ∀ s t : Node L w, Step s t → edge s ∈ bands K i →
      ‖(A (stamp (P.embed s))).toContinuousLinearMap -
        (B (stamp (Q.embed s))).toContinuousLinearMap‖ ≤ ε) :
    let o := offset w (outer K L i d)
    let t := offset w (endpointMark i d)
    Clipping.Close (inward A o t) (inward B o t)
      (PhysicalBand.band p v A K M i d).g (PhysicalBand.band p u B K N i d).g
      (spanLength o t) D (2*ε) (C*(2*ε)) := by
  have h := ha.close hb hc hs hk (P.old_right hi) (Q.old_right hi)
    (fun r hr => (P.old_counts hi r hr).symm.trans (Q.old_counts hi r hr))
    ((P.old_outer hi d).symm.trans (Q.old_outer hi d))
    ((P.old_endpoint hi d).symm.trans (Q.old_endpoint hi d)) hA hB hp
  dsimp only at h
  rw [← P.old_outer hi d, ← P.old_endpoint hi d] at h
  apply h
  intro j hj hj'
  obtain ⟨s,t,hst,rfl,hs⟩ := band_step hk (P.old_left hi) d j hj hj'
  have h' := he s t hst hs
  rw [(P.old_band_step hi hs hst).2.1, (Q.old_band_step hi hs hst).2.1] at h'
  exact h'

/-- At an actual switch both copies of the band compare on exactly the
interval selected by the boundary row of the shorter common prefix. -/
theorem endpoint_close {a : ℕ → Mode M → Transfer} {b : ℕ → Mode N → Transfer}
    {s : Node L w} {i : Mode L} (hsp : Endpoint s)
    (hact : i.val ∈ activeAt (edge s)) (hmiss : i.val ∉ supportAt (chart s))
    (ha : BandNear p K v (fun j => a j (P.embedMode i)) i.val δ)
    (hb : BandNear p K u (fun j => b j (Q.embedMode i)) i.val δ)
    (hc : 0 ≤ C) (hs : ∀ x ∈ p.recorded K, Samples x δ C)
    (hk : 0 < K) (hi : Aligned.Old m K i.val)
    (hA : (PhysicalBand.band p v (fun j => a j (P.embedMode i)) K M i.val
      (switchSide s)).Bounded D)
    (hB : (PhysicalBand.band p u (fun j => b j (Q.embedMode i)) K N i.val
      (switchSide s)).Bounded D)
    (hp : 0 ≤ ε)
    (he : ∀ y z : Node L w, Step y z → edge y ∈ bands K i.val →
      ‖(a (stamp (P.embed y)) (P.embedMode i)).toContinuousLinearMap -
        (b (stamp (Q.embed y)) (Q.embedMode i)).toContinuousLinearMap‖ ≤ ε) :
    let o := outerStamp K s i
    let t := stamp s
    Clipping.Close (inward (fun j => a j (P.embedMode i)) o t)
      (inward (fun j => b j (Q.embedMode i)) o t)
      (PhysicalBand.divisors p K a (P.embed s) (P.embedMode i))
      (PhysicalBand.divisors p K b (Q.embed s) (Q.embedMode i))
      (spanLength o t) D (2*ε) (C*(2*ε)) := by
  have h := BandNear.aligned_close P Q ha hb hc hs hk hi hA hB hp he
  dsimp only
  rw [outerStamp_eq, endpoint_stamp hsp, switch_mark hsp hact hmiss]
  simp only [PhysicalBand.divisors, switchSide, P.index_zero_iff, Q.index_zero_iff,
    Aligned.Plan.val_embedMode]
  exact h

end Kirchhoff.Gevrey.MovingSpectrum
