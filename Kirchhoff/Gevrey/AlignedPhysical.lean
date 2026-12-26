module

public import Kirchhoff.Gevrey.AlignedReturns
public import Kirchhoff.Gevrey.MovingSpectrumTails
public import Kirchhoff.Gevrey.PhysicalBand

@[expose] public section

/-!
# Physical transfers at the matched sources

A band label may have generation larger than the cutoff of the common
prefix. Its mode is formed in each actual table, using retention of the
test there. At outgoing returns the stored cut-indexed operators are
adjugates of the chronological operators, which preserves norm distances.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Aligned

open Cascade Cascade.Trial Cascade.Directions Cascade.BandTransport
open Cascade.HalfStay (Route)
open MovingProduct MovingSpectrum Finset
open scoped Classical

variable {m B K L N N' j r : ℕ} {a b w : ℕ → ℕ} {p : Route} {i : Label}
  {T : ℕ → Mode N → Transfer} {S : ℕ → Mode N' → Transfer}
  {P : Plan m B L N w a} {Q : Plan m B L N' w b}
  {γ Δ : ℝ}

/-- The same estimate as the one-cell comparison for the trial equation. -/
def Close (p : Route) (K : ℕ) (w : ℕ → ℕ) (T : ℕ → Mode N → Transfer) (γ : ℝ) : Prop :=
  ∀ e < 4*N, ∀ i : Mode N, e ∈ bands K i.val → ∀ j < length w e,
    ‖factors (fun q => T q i) (offset w e) j - cell p w i.val e j‖ ≤ γ

/-- Only comparisons at the two actual step sources are required.
No estimate on a skipped step relative to the shorter table is used. -/
def Matched (K : ℕ) (P : Plan m B L N w a) (Q : Plan m B L N' w b)
    (T : ℕ → Mode N → Transfer) (S : ℕ → Mode N' → Transfer) (Δ : ℝ) : Prop :=
  ∀ s t : Node L w, Step s t → ∀ i : Label, edge s ∈ bands K i →
    ∀ (h : i.1 ≤ N) (h' : i.1 ≤ N'),
      ‖(T (stamp (P.embed s)) (Trial.mode i h)).toContinuousLinearMap -
        (S (stamp (Q.embed s)) (Trial.mode i h')).toContinuousLinearMap‖ ≤ Δ

/-- This optional form reads the same angle in chronological order. -/
theorem phase_chronological (H : Half) (d : HalfStay.Data) :
    H.phase d = ∑ j ∈ range H.count,
      Elliptic.angle (H.W d (if d.out then H.count-1-j else j)) := by
  by_cases ho : d.out
  · simp only [Half.phase,ite_eq_left ho]
    exact (sum_range_reflect (fun j => Elliptic.angle (H.W d j)) H.count).symm
  · simp [Half.phase,ho]

theorem physical_slot (w : ℕ → ℕ) (A : ℕ → Transfer) (r j : ℕ) :
    (PhysicalBand.half w A r).A j =
      if r%2 = 0 then adjugate (factors A (offset w (r/2)) (slot w r j))
      else factors A (offset w (r/2)) (slot w r j) := by
  simp only [PhysicalBand.half,slot]
  split
  · rw [reversed,show w (r/2)-(j+1) = w (r/2)-1-j by omega]
  · rw [factors,factors,add_assoc]

theorem nominal_slot (p : Route) (i : Label) (hj : j < w (halfMark r)) :
    cell p w i (r/2) (slot w r j) =
      if r%2 = 0 then adjugate (p.A i r j) else p.A i r j := by
  rw [cell,slot]
  by_cases ho : r%2 = 0
  · rw [mark_left ho] at hj
    simp only [ite_eq_left ho]
    rw [ite_eq_left (by omega),show (2*(r/2))=r by omega,
      show w (r/2)-(w (r/2)-1-j+1) = j by omega]
  · simp only [ite_eq_right ho]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),show (2*(r/2)+1)=r by omega,
      Nat.add_sub_cancel_left]

theorem Close.half (hc : Close p K w T γ) (i : Mode N) (hr : r/2 < 4*N)
    (hb : r/2 ∈ bands K i.val) (hj : j < w (halfMark r)) :
    ‖(PhysicalBand.half w (fun q => T q i) r).A j - p.A i.val r j‖ ≤ γ := by
  have h := hc _ hr i hb _ (slot_lt hj)
  rw [nominal_slot p i.val hj] at h
  rw [physical_slot]
  split
  · rename_i ho
    rw [ite_eq_left ho] at h
    rw [← norm_adjugate,adjugate_sub,adjugate_adjugate]
    exact h
  · rename_i ho
    rwa [ite_eq_right ho] at h

theorem Matched.half (h : Matched K P Q T S Δ) (hr : r/2 < 4*L) (hb : r/2 ∈ bands K i)
    (hi : i.1 ≤ N) (hi' : i.1 ≤ N') (hj : j < w (halfMark r)) :
    ‖(PhysicalBand.half b (fun q => S q (Trial.mode i hi')) r).A
        (scatter (w (halfMark r)) (Q.extra (halfMark r)) j) -
      (PhysicalBand.half a (fun q => T q (Trial.mode i hi)) r).A
        (scatter (w (halfMark r)) (P.extra (halfMark r)) j)‖ ≤ 2*Δ := by
  have hh := h _ _ (return_step hr hj) i hb hi hi'
  have he (U : ℕ → ℕ) (W : ℕ → Transfer) (k : ℕ) (h : k < U (halfMark r))
      {M : ℕ} (hM : r/2 < 4*M) :
      factors W (offset U (r/2)) (slot U r k) =
        ofPairOp (W (stamp (returnSource hM h))).toContinuousLinearMap := rfl
  rw [P.source_embed hr hj,Q.source_embed hr hj] at hh
  rw [physical_slot,physical_slot]
  split <;> try rw [norm_adjugate_sub]
  all_goals
    rw [he _ _ _ (Q.scatter_count hj) (Q.returnEdge hr),
      he _ _ _ (P.scatter_count hj) (P.returnEdge hr),norm_sub_rev,← map_sub]
    exact (ofPairOp_bound _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

end Kirchhoff.Gevrey.Aligned
