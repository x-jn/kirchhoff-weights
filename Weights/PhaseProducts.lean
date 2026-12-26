module

public import Weights.PhaseHalf

@[expose] public section

/-!
# Uniform subproduct bounds on cuts and on full bands

A bounded number of halves suffices. Only the number of half-stays
appears in the constants. Their lengths and the dependence of those
lengths on the schedule drop out of the bounds.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.BandLimit Finset

variable {T : ℕ → Op} {p : ℕ → ℕ} {a m b n L K : ℕ} {B C ε : ℝ}
    {i : Label} {E : Label → ℕ → Prop} {S₀ H : ℕ → ℝ} {e : ℕ → ℕ}

theorem ProductBound.mono (h : ProductBound T a b B) (hc : B ≤ C) :
    ProductBound T a b C :=
  fun s n hs hn => (h s n hs hn).trans hc

theorem ProductBound.empty (T : ℕ → Op) (a : ℕ) : ProductBound T a a 1 := by
  intro s n hs hn
  simp [show n = 0 by omega]

theorem ProductBound.one (hB : 1 ≤ B) (h : ‖T a‖ ≤ B) : ProductBound T a (a+1) B := by
  intro s n hs hn
  by_cases he : n = 0
  · simpa [he] using hB
  rw [show s = a by omega, show n = 0+1 by omega, segment_succ]
  simpa using h

theorem ProductBound.join (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hl : ProductBound T a m B) (hr : ProductBound T m b C) :
    ProductBound T a b (B*C) := by
  intro s n hs hn
  by_cases h : s+n ≤ m
  · exact (hl _ _ hs h).trans (le_mul_of_one_le_right (zero_le_one.trans hB) hC)
  by_cases h' : m ≤ s
  · exact (hr _ _ h' hn).trans (le_mul_of_one_le_left (zero_le_one.trans hC) hB)
  have ht : segment T s n = travel T s (s+n) := by rw [travel,Nat.add_sub_cancel_left]
  rw [ht,travel_split _ (by omega : s ≤ m) (by omega : m ≤ s+n),mul_comm B C]
  refine (norm_mul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (zero_le_one.trans hC))
  · exact hr _ _ le_rfl (by omega)
  · exact hl _ _ hs (by omega)

theorem ProductBound.chain (hB : 1 ≤ B)
    (h : ∀ j, a ≤ j → j < a+n → ProductBound T (p j) (p (j+1)) B) :
    ProductBound T (p a) (p (a+n)) (B^n) := by
  induction n with
  | zero => simpa using ProductBound.empty T (p a)
  | succ n ih =>
    rw [pow_succ,show a+(n+1) = a+n+1 by omega]
    exact ProductBound.join (one_le_pow₀ hB) hB
      (ih (fun j hj hk => h j hj (by omega))) (h _ (by omega) (by omega))

theorem ProductBound.each (hB : 1 ≤ B) (hn : n ≤ L)
    (h : ∀ j, a ≤ j → j < a+n → ‖T j‖ ≤ B) :
    ProductBound T a (a+n) (B^L) :=
  (ProductBound.chain (p := id) (n := n) (a := a) hB
    (fun j hj hk => ProductBound.one hB (h j hj hk))).mono (pow_le_pow_right₀ hB hn)

/-- A test cannot cross the active switch interval. -/
theorem MarkTest.size (t : MarkTest K E i a b) :
    b-a ≤ 4*K+3 := by
  have hl := t.lt
  have hs := t.edges a le_rfl hl
  have ht := (mem_bands_iff ..).mp (t.edges (b-1) (by omega) (by omega))
  unfold WithinBand at ht
  rcases mem_union.mp hs with hp|hf
  · rw [pastBand,mem_Ico] at hp
    have hb : b ≤ introEdge i := by
      by_contra! h
      have h₀ := (mem_bands_iff ..).mp (t.edges (introEdge i) hp.2.le h)
      exact h₀.2 ((mem_active_iff ..).mpr ⟨le_rfl,intro_le_remove i⟩)
    have hu : introEdge i ≤ 4*i.1 := Nat.sub_le ..
    omega
  · rw [futureBand,mem_Ico] at hf
    have hu : 4*i.1 ≤ removeEdge i := Nat.le_add_right ..
    omega

/-- Includes the first flight. Choosing m = 2*M gives the prefix through
the current middle, and m = 2*b−1 gives the complete test product. -/
theorem MarkTest.through (t : MarkTest K E i a b) (hB : 1 ≤ B)
    (hm : 2*a+1 ≤ m) (hm' : m ≤ 2*b-1) (hf : ‖T (outCut S₀ H e a)‖ ≤ B)
    (hell : ∀ j, j/2 ∈ bands K i → ¬E i (halfMark j) → 2*a+1 ≤ j → j < m →
      ProductBound T (halfCut S₀ H e j) (halfCut S₀ H e (j+1)) B) :
    ProductBound T (outCut S₀ H e a) (halfCut S₀ H e m) (B^(2*(4*K+3)+1)) := by
  have hg := markTest_iff_gap.mp t
  have hlen := t.size
  have h := ProductBound.chain (T := T) (p := halfCut S₀ H e)
    (a := 2*a+1) (n := m-(2*a+1)) hB (fun j hj hk =>
      hell j (hg.covered _ (by omega) (by omega)) (hg.between _ (by omega) (by omega))
        hj (by omega))
  rw [Nat.add_sub_of_le hm,halfCut_odd,inCut_next] at h
  rw [pow_succ']
  exact ProductBound.join hB (one_le_pow₀ hB) (ProductBound.one hB hf)
    (h.mono (pow_le_pow_right₀ hB (by omega)))

def chainCost (B : ℝ) (L : ℕ) := ((B+1)^L)^2 * L

/-- A common error bound for a bounded number of whole half-stays,
provided their actual subproducts are uniformly bounded. -/
theorem grouped_change {f : ℕ → Op} (hB : 1 ≤ B) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hn : n ≤ L) (hp : Monotone p)
    (h : ∀ j, a ≤ j → j < a+n → ProductBound T (p j) (p (j+1)) B)
    (he : ∀ j, a ≤ j → j < a+n → ‖travel T (p j) (p (j+1)) - f j‖ ≤ ε) :
    ‖travel T (p a) (p (a+n)) - segment f a n‖ ≤ chainCost B L * ε := by
  let u j := travel T (p j) (p (j+1))
  have hu (j : ℕ) (hj : a ≤ j) (hk : j < a+n) : ‖u j‖ ≤ B :=
    (h j hj hk).travel_le (hp (Nat.le_succ j))
  have hf (j : ℕ) (hj : a ≤ j) (hk : j < a+n) : ‖f j‖ ≤ B+1 := by
    have hs := norm_sub_norm_le (f j) (u j)
    rw [norm_sub_rev] at hs
    have he' : ‖u j-f j‖ ≤ ε := he j hj hk
    linarith [hu j hj hk]
  have hp' : 1 ≤ B+1 := by linarith
  have hb := ProductBound.each hp' hn (T := u) (a := a)
    (fun j hj hk => (hu j hj hk).trans (by linarith))
  have h₁ : 0 ≤ (B+1)^L := zero_le_one.trans (one_le_pow₀ hp')
  have he' := travel_change (w := fun _ => 1) (C := ε) h₁ hb (ProductBound.each hp' hn hf)
    (fun j hj hk => (he j hj hk).trans_eq (mul_one ε).symm)
  rw [travel,travel,Nat.add_sub_cancel_left,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,
    nsmul_eq_mul,mul_one] at he'
  rw [← group_travel hp (f := u) (fun _ _ _ => rfl)]
  refine he'.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
    (by positivity)).trans_eq ?_)
  rw [chainCost]
  ring

/-- The actual flight may be included before comparing the normalized
outgoing factor, at the cost of its operator norm. -/
theorem rank_after_flight (F P : Op) (x : Plane) (y : Row) :
    ‖F * P - rank (F x) y‖ ≤ ‖F‖ * ‖P - rank x y‖ := by
  have hh : rank (F x) y = F * rank x y := by
    apply ContinuousLinearMap.ext
    intro z
    change y z • F x = F (y z • x)
    rw [map_smul]
  rw [hh,← mul_sub]
  exact norm_mul_le ..

end Kirchhoff.Weights.Phase
