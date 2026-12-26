module

public import Kirchhoff.Gevrey.PhysicalBand
public import Kirchhoff.Gevrey.ClippingTrial

@[expose] public section

/-!
# Chronological identification of the true passive matrices

An outgoing flight is inserted only after reversing the returns. The
outer endpoint of a future band includes the actual finite cutoff.
-/

noncomputable section

namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Cascade.Trial Cascade.Directions Cascade.BandTransport
open Cascade.BandLimit (Model)
open Cascade.HalfStay (Route endpointMark)
open Cascade.Products (segment segment_succ)
open scoped Classical

variable {N K : ℕ} {w : ℕ → ℕ} {p : Route}
  {T : ℕ → Transfer} {u : ℕ} {a b : Arcs}

def AtStamp (T : ℕ → Transfer) (u : ℕ) (a : Arcs) : Prop :=
  ∀ j < a.count, a.T j = factors T u j

theorem AtStamp.append (h : AtStamp T u a) (h' : AtStamp T (u+a.count) b) :
    AtStamp T u (a.append b) := by
  intro j hj
  change j < a.count+b.count at hj
  by_cases hja : j < a.count
  · simpa only [Arcs.append, Arcs.splice, hja, ↓reduceIte] using h j hja
  · simp only [Arcs.append, Arcs.splice, hja, ↓reduceIte]
    rw [h' _ (by omega)]
    unfold factors
    rw [show u + a.count + (j-a.count) = u+j by omega]

theorem count_even (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer) (i : Label) (m : ℕ) :
    (arcs p w T i (2*m)).count = w m + 1 := by
  rw [count_arcs, count_even_half]

theorem count_odd (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer) (i : Label) (m : ℕ) :
    (arcs p w T i (2*m+1)).count = w (m+1) := by
  rw [count_arcs, count_odd_half]

theorem even_at (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer) (i : Label) (m : ℕ) :
    AtStamp T (offset w m) (arcs p w T i (2*m)) := by
  intro j hj
  rw [count_even] at hj
  have hm : halfMark (2*m) = m := by unfold halfMark; omega
  have ho : (p.data i (2*m)).out := show (2*m)%2 = 0 by omega
  simp only [arcs, MovingProduct.Half.arcs, ho, ↓reduceIte, MovingProduct.Half.returns,
    Arcs.append, Arcs.reverse, Arcs.splice, Arcs.single, count_half, hm, reversed]
  split
  · rw [A_even, adjugate_adjugate, show w m - (w m - (j + 1) + 1) = j by omega]
  · rw [flight_even, show j = w m by omega]

theorem odd_at (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer) (i : Label) (m : ℕ) :
    AtStamp T (offset w m + (w m+1)) (arcs p w T i (2*m+1)) := by
  intro j _
  have ho : ¬(p.data i (2*m+1)).out := show (2*m+1)%2 ≠ 0 by omega
  simp only [arcs, MovingProduct.Half.arcs, ho, ↓reduceIte, MovingProduct.Half.returns, A_odd]

theorem offset_collect (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer)
    (i : Label) (r k : ℕ) :
    offset w r + (Arcs.collect (arcs p w T i) (2*r) (2*k)).count = offset w (r+k) := by
  rw [count_collect, offset_add_count]

theorem collect_at (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer)
    (i : Label) (r k : ℕ) :
    AtStamp T (offset w r) (Arcs.collect (arcs p w T i) (2*r) (2*k)) := by
  induction k with
  | zero =>
    intro j hj
    exact (Nat.not_lt_zero j hj).elim
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, Arcs.collect, Arcs.collect,
      show 2*r+(2*k+1) = 2*(r+k)+1 by omega, show 2*r+2*k = 2*(r+k) by omega]
    apply AtStamp.append
    · apply ih.append
      rw [offset_collect]
      exact even_at p w T i _
    · simp only [Arcs.append, ← Nat.add_assoc, offset_collect, count_even]
      exact odd_at p w T i _

theorem inward_forward (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer)
    (i : Label) (r t : ℕ) :
    let a := Arcs.collect (arcs p w T i) (2*r) (2*(t-r))
    ∀ j < a.count, a.T j = inward T (offset w r) (offset w t) j := by
  intro a j hj
  by_cases hr : r ≤ t
  · rw [inward, ite_eq_left ((offset_strictMono w).monotone hr)]
    exact collect_at p w T i r (t-r) j hj
  · simp [a, show t-r = 0 by omega, Arcs.collect, Arcs.empty] at hj

theorem inward_backward (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer)
    (i : Label) (r t : ℕ) :
    let a := Arcs.collect (arcs p w T i) (2*r) (2*(t-r))
    ∀ j < a.reverse.count, a.reverse.T j = inward T (offset w t) (offset w r) j := by
  intro a j hj
  change j < a.count at hj
  by_cases hr : r < t
  · have hu : offset w t - offset w r = a.count := by
      have hc : offset w r + a.count = offset w t := by
        dsimp only [a]
        rw [offset_collect, Nat.add_sub_of_le hr.le]
      omega
    rw [inward, ite_eq_right (not_le_of_gt (offset_strictMono w hr)), hu]
    change adjugate (a.T (a.count-(j+1))) =
      adjugate (factors T (offset w r) (a.count-(j+1)))
    exact congrArg adjugate (collect_at p w T i r (t-r) (a.count-(j+1)) (by
      change _ < a.count
      omega))
  · simp [a, show t-r = 0 by omega, Arcs.collect, Arcs.empty] at hj

theorem inward_band (p : Route) (w : ℕ → ℕ) (T : ℕ → Transfer)
    (K N : ℕ) (i : Label) (d : BandSide) :
    let a := band p w T K N i d
    ∀ j < a.count, a.T j =
      inward T (offset w (outer K N i d)) (offset w (endpointMark i d)) j := by
  cases d with
  | past =>
    simp only [band, chronological, outer, endpointMark, Model.first, Model.size,
      pastBand, Nat.card_Ico]
    exact inward_forward p w T i _ _
  | future =>
    simp only [band, chronological, outer, endpointMark, Model.first, Model.size,
      futureBand, Nat.card_Ico]
    exact inward_backward p w T i _ _

variable {s : Node N w} {i : Mode N}

/-- The length identification includes the first, empty past band. -/
theorem count_span (p : Route) (T : ℕ → Transfer) (hK : 0 < K)
    (hs : Endpoint s) (ha : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    (band p w T K N i.val (switchSide s)).count = spanLength (outerStamp K s i) (stamp s) := by
  rw [count_band, BandTransport.count_band, bandStamp_span hK hs ha he]
  rfl

theorem inward_endpoint (p : Route) (T : ℕ → Transfer) (K : ℕ)
    (hs : Endpoint s) (ha : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    let a := band p w T K N i.val (switchSide s)
    ∀ j < a.count, a.T j = inward T (outerStamp K s i) (stamp s) j := by
  rw [outerStamp_eq, endpoint_stamp hs, switch_mark hs ha he]
  exact inward_band p w T K N i.val (switchSide s)

theorem scaled_segment_eq {F : ℕ → Op}
    (h : ∀ j < a.count, a.T j = F j) {r n : ℕ} (hn : r+n ≤ a.count) :
    segment (scaled F a.g) r n = segment (scaled a.T a.g) r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segment_succ, segment_succ, ih (by omega)]
    simp only [scaled, h (r+n) (by omega)]

/-- The positive normalization used by the clipped boundary equation is
precisely the one on the concatenation of the actual half-stays. -/
theorem block_eq (p : Route) (T : ℕ → Mode N → Transfer) (hK : 0 < K)
    (hs : Endpoint s) (ha : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    let a := band p w (fun k => T k i) K N i.val (switchSide s)
    Clipping.bandBlock (fun k => T k i) (divisors p K T s i) (outerStamp K s i) (stamp s) =
      a.weight⁻¹ • a.transfer := by
  intro a
  have hl : a.count = _ := count_span p (fun k => T k i) hK hs ha he
  change segment (scaled (inward (fun k => T k i) (outerStamp K s i) (stamp s)) a.g)
    0 (spanLength (outerStamp K s i) (stamp s)) = _
  rw [← hl, scaled_segment_eq (inward_endpoint p (fun k => T k i) K hs ha he)
    (show 0+a.count ≤ a.count by omega), segment_scaled]
  rfl

end Kirchhoff.Gevrey.PhysicalBand
