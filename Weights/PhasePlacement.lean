module

public import Weights.PhaseDivisor
public import Weights.PhaseRaw

@[expose] public section

/-!
# The chronological signed factors of an observed band

Every scalar divisor is the actual root evaluated at the moving
corrected return. The same placement works on the two passive bands,
on every subproduct and on the empty initial band.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Gevrey.MovingProduct

variable {r : HalfStay.Route} {i : Label} {a b j k : ℕ}
    {S H : ℕ → ℝ} {e : ℕ → ℕ} {T : Label → ℕ → Op} {A : ℝ}

def observed (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (T : Label → ℕ → Op) (i : Label) (j : ℕ) :=
  sample (r.data i j) (T i) (halfCut S H e j) (blockLength S H e j)

def periodFactor (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (T : Label → ℕ → Op) (i : Label) (j : ℕ) :=
  (observed r S H e T i j).b (r.data i j)

def divisors (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (T : Label → ℕ → Op) (i : Label) :=
  place S H e (periodFactor r S H e T i)

theorem divisors_one (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (T : Label → ℕ → Op) (i : Label) (k : ℕ) :
    1 ≤ |divisors r S H e T i k| :=
  place_one S H e (fun _ _ => Gevrey.MovingSpectrum.root_ge _) k

theorem factors_out (r : HalfStay.Route) (T : Label → ℕ → Op) (i : Label)
    (hj : j%2 = 0) (hk : k < blockLength S H e j) :
    (observed r S H e T i j).factors (r.data i j) k =
      reverseOp (scaled (T i) (divisors r S H e T i)) (halfEnd S H e j) k := by
  have he : onReturn S H e j (halfEnd S H e j - (k+1)) := by
    unfold onReturn
    unfold blockLength at hk
    constructor <;> omega
  have hg : divisors r S H e T i (halfEnd S H e j - (k+1)) =
      periodFactor r S H e T i j k := by
    rw [divisors,place_at _ he,depth,ite_eq_left hj,
      show halfEnd S H e j - (halfEnd S H e j - (k+1)+1) = k by
        unfold blockLength at hk; omega]
  have hu : (observed r S H e T i j).A = reverseOp (T i) (halfEnd S H e j) := by
    simp only [observed,sample,ite_eq_left (show (r.data i j).out from hj),block_end]
  change (periodFactor r S H e T i j k)⁻¹ • (observed r S H e T i j).A k = _
  rw [hu,← scaled_reverse,scaled,mirror,hg]

theorem factors_in (r : HalfStay.Route) (T : Label → ℕ → Op) (i : Label)
    (hj : j%2 ≠ 0) (hk : k < blockLength S H e j) :
    (observed r S H e T i j).factors (r.data i j) k =
      shift (scaled (T i) (divisors r S H e T i)) (halfCut S H e j) k := by
  have he : onReturn S H e j (halfCut S H e j + k) :=
    ⟨Nat.le_add_right ..,by unfold blockLength at hk; omega⟩
  have hg : divisors r S H e T i (halfCut S H e j + k) =
      periodFactor r S H e T i j k := by
    rw [divisors,place_at _ he,depth,ite_eq_right hj,Nat.add_sub_cancel_left]
  have hu : (observed r S H e T i j).A = shift (T i) (halfCut S H e j) := by
    simp only [observed,sample,ite_eq_right (show ¬(r.data i j).out from hj)]
  change (periodFactor r S H e T i j k)⁻¹ • (observed r S H e T i j).A k = _
  rw [hu,shift,shift,scaled,hg]

theorem segment_ext {U V : ℕ → Op} (h : ∀ k < a+b, U k = V k) :
    segment U a b = segment V a b := by
  have hx := travel_congr (a := a) (b := a+b) (fun k _ hk => h k hk)
  simpa only [travel,Nat.add_sub_cancel_left] using hx

theorem block_out (r : HalfStay.Route) (T : Label → ℕ → Op) (i : Label)
    (hj : j%2 = 0) (hab : a+b ≤ blockLength S H e j) :
    segment ((observed r S H e T i j).factors (r.data i j)) a b =
      adjugate (segment (scaled (T i) (divisors r S H e T i)) (halfEnd S H e j - (a+b)) b) := by
  rw [segment_ext (a := a) (b := b) (fun k hk => factors_out r T i hj (hk.trans_le hab)),
    segment_reverse _ (hab.trans (Nat.sub_le ..))]

theorem block_in (r : HalfStay.Route) (T : Label → ℕ → Op) (i : Label)
    (hj : j%2 ≠ 0) (hab : a+b ≤ blockLength S H e j) :
    segment ((observed r S H e T i j).factors (r.data i j)) a b =
      segment (scaled (T i) (divisors r S H e T i)) (halfCut S H e j+a) b := by
  rw [segment_ext (a := a) (b := b) (fun k hk => factors_in r T i hj (hk.trans_le hab)),
    segment_shift]

theorem signed_travel (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (T : Label → ℕ → Op) (i : Label) (j : ℕ) :
    signedReturns (r.data i j) (observed r S H e T i j) =
      travel (scaled (T i) (divisors r S H e T i)) (halfCut S H e j) (halfEnd S H e j) := by
  have hl : (observed r S H e T i j).count = blockLength S H e j := rfl
  have hb : 0 + blockLength S H e j ≤ blockLength S H e j := (Nat.zero_add _).le
  rw [signedReturns,hl]
  split
  next hj =>
    rw [backwards,block_out r T i hj hb,adjugate_adjugate,Nat.zero_add,
      blockLength,Nat.sub_sub_self (block_order ..).1]
    rfl
  next hj =>
    rw [block_in r T i hj hb,Nat.add_zero]
    rfl

theorem Partial.bound (h : Partial (r.data i j) (observed r S H e T i j) A) :
    ProductBound (scaled (T i) (divisors r S H e T i)) (halfCut S H e j) (halfEnd S H e j)
      A := by
  intro y b hy hy'
  by_cases hj : j%2 = 0
  · have hb : halfEnd S H e j - (y+b) + b ≤ blockLength S H e j := by
      unfold blockLength
      omega
    have hu := h.2 _ _ hb
    rw [block_out r T i hj hb,norm_adjugate,
      show halfEnd S H e j - (halfEnd S H e j - (y+b) + b) = y by omega] at hu
    exact hu
  · have hb : y - halfCut S H e j + b ≤ blockLength S H e j := by
      unfold blockLength
      omega
    have hu := h.2 _ _ hb
    rw [block_in r T i hj hb,Nat.add_sub_of_le hy] at hu
    exact hu

end Kirchhoff.Weights.Phase
