module

public import Weights.OldPeriod

@[expose] public section

/-!
# Old passive propagation along a block of arcs

Both actual and ideal returns are specified by coefficient profiles
on [0,1] and positive durations. A long half stay pays for the two
changes of form, a geometric sum from the cut and a summable path error.
A short block uses only the common mean and counts all its arcs.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.PassiveTransfer Cascade.Products Gevrey.Averaging
open Finset Real Period

variable {M ρ r : ℝ} {n : ℕ} {e : ℕ → ℝ}

theorem Period.Slow.one (hs : Period.Slow M ρ) (hM : 1 ≤ M) : ρ ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hM (n := 5)) hs.1.le
  linarith only [h, hs.2, hs.1]

/-- This dominates the geometric error in either orientation, even if
one endpoint of the half stay is outside the chosen subinterval. -/
def fade (r : ℝ) (n k : ℕ) := r ^ k + r ^ (n-1-k)

def fadeCost (r : ℝ) := 2*(1-r)⁻¹

theorem fade_bound {k d : ℕ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : k ≤ d ∨ n-1-k ≤ d) : r^d ≤ fade r n k := by
  rcases h with h|h
  · exact (pow_le_pow_of_le_one hr hr' h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_of_le_one hr hr' h).trans (le_add_of_nonneg_left (by positivity))

theorem fade_sum (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) :
    ∑ k ∈ range n, fade r n k ≤ fadeCost r := by
  have h := (summable_geometric_of_lt_one hr hr').sum_le_tsum (range n) (fun k _ => by
    exact pow_nonneg hr k)
  rw [tsum_geometric_of_lt_one hr hr'] at h
  unfold fade fadeCost
  rw [sum_add_distrib, sum_range_reflect (fun k => r^k), two_mul]
  exact add_le_add h h

def longRate (M r : ℝ) :=
  8*M^5 + 64*M^5 * Period.transferLip M * (M * fadeCost r)

def driftRate (M : ℝ) :=
  64*M^5 * Period.transferLip M + 4*M * Period.lip M + 4*M

def shortRate (M : ℝ) := 64*M^5 * M^3

theorem longRate_nonneg (hM : 0 ≤ M) (hr : r < 1) : 0 ≤ longRate M r := by
  have hp := sub_pos.mpr hr
  unfold longRate Period.transferLip fadeCost
  positivity

theorem driftRate_nonneg (hM : 0 ≤ M) : 0 ≤ driftRate M := by
  unfold driftRate Period.transferLip Period.lip
  positivity

theorem shortRate_nonneg (hM : 0 ≤ M) : 0 ≤ shortRate M := by
  unfold shortRate
  positivity

/-- Chronological action of a sequence of actual arcs in a single
generation. A zero-length segment is included. -/
def product (a : ℕ → Period) (ρ : ℝ) (n : ℕ) : Op :=
  segment (fun k => (a k).U ρ) 0 n

theorem product_append (a : ℕ → Period) (ρ : ℝ) (m n : ℕ) :
    product a ρ (m+n) = product (fun i => a (m+i)) ρ n * product a ρ m := by
  unfold product
  rw [segment_add, Nat.zero_add]
  have hs := segment_shift (fun i => (a i).U ρ) m 0 n
  rw [Nat.add_zero] at hs
  rw [← hs]

theorem product_physical {c : ℕ → ℝ → ℝ} (hc : ∀ k, Continuous (c k))
    (t : ℕ → ℝ) (ρ : ℝ) (n : ℕ) :
    product (fun k => ofPhysical (c k) (t k)) ρ n =
      segment (fun k => transfer (c k) ρ 0 (t k)) 0 n := by
  unfold product
  exact congrArg (fun f => segment f 0 n)
    (funext (fun k => U_physical (hc k) ρ (t k)))

/-- Coordinate-free endpoint comparison for the common slow model. -/
def E (b : ℝ) (z : Pair) := quad (basic b) z

theorem E_nonneg (hM : 1 ≤ M) {b : ℝ} (hb : Admissible M b) (z : Pair) :
    0 ≤ E b z := (near_basic hb).nonneg hM z

theorem E_form (p : Period) (z : Pair) (hp : Valid M p)
    (hM : Real.exp 1 ≤ M) (hs : Period.Slow M ρ) :
    Distortion (4*M^5*ρ) (E p.meanValue z) (quad (p.B ρ) z) := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  have h := hp.near hM hs
  refine (change_form hm (near_basic h.1) h z).mono
    ((near_basic h.1).nonneg hm _) (h.nonneg hm _) ?_
  exact (mul_le_mul_of_nonneg_left (hp.B_sub_basic hM hs) (by positivity)).trans_eq (by ring)

/-- A long half stay with no upper bound on its length. The parameter at
the target of the last arc also enters this estimate. -/
theorem long_block (hM : Real.exp 1 ≤ M) (hs : Period.Slow M ρ)
    (hr : 0 ≤ r) (hr' : r < 1)
    {a p : ℕ → Period} (ha : ∀ k < n, Valid M (a k))
    (hp : ∀ k ≤ n, Valid M (p k))
    (hε : ∀ k < n, 0 ≤ e k)
    (hnear : ∀ k < n, Close (a k) (p k) (M*fade r n k + e k))
    (hmove : ∀ k < n, Close (p (k+1)) (p k) (e k))
    (z : Pair) :
    Distortion (longRate M r * ρ + driftRate M * (∑ k ∈ range n, e k))
      (E (p 0).meanValue z) (E (p n).meanValue (product a ρ n z)) := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  have hρ := hs.1
  have hρ' := hs.one hm
  have he : 0 ≤ ∑ k ∈ range n, e k :=
    sum_nonneg (fun k hk => hε k (mem_range.mp hk))
  have hl : 0 ≤ Period.lip M := by unfold Period.lip; positivity
  have hl' : 0 ≤ Period.transferLip M := by unfold Period.transferLip; positivity
  have hmoves : ∑ k ∈ range n, ‖(p (k+1)).B ρ - (p k).B ρ‖ ≤
      Period.lip M * ∑ k ∈ range n, e k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp hk
    exact (hmove k hk').B_sub (hp (k+1) hk') (hp k hk'.le) hM hs
  have herr : ∑ k ∈ range n, ‖(a k).U ρ - (p k).U ρ‖ ≤
      Period.transferLip M * ρ * (M*fadeCost r + ∑ k ∈ range n, e k) := by
    calc
      _ ≤ ∑ k ∈ range n, Period.transferLip M * ρ * (M*fade r n k + e k) := by
        refine sum_le_sum fun k hk => ?_
        have hk' := mem_range.mp hk
        exact (hnear k hk').U_sub (ha k hk') (hp k hk'.le) hM hs
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (fade_sum hr hr' _) hm0) le_rfl) (by positivity)
  have ht := chain (n := n) (b := fun k => (p k).meanValue)
    (B := fun k => (p k).B ρ) (T := fun k => (a k).U ρ) (U := fun k => (p k).U ρ)
    hm (fun k hk => (hp k hk).near hM hs) (fun k hk => (ha k hk).U_norm hM hs)
    (fun k hk => (hp k hk.le).U_norm hM hs) (fun k hk => (ha k hk).area ρ)
    (fun k hk => (hp k hk.le).invariant ρ) z
  have h0 := hp 0 (Nat.zero_le n)
  have hn := hp n le_rfl
  have h := ((E_form (p 0) z h0 hM hs).trans ht).trans
    (E_form (p n) (product a ρ n z) hn hM hs).symm
  refine h.mono (E_nonneg hm h0.2.mean_bounds _) (E_nonneg hm hn.2.mean_bounds _) ?_
  have h₁ := mul_le_mul_of_nonneg_left herr (show 0 ≤ 64*M^5 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hmoves (show 0 ≤ 4*M by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hρ'
    (show 0 ≤ 64*M^5 * Period.transferLip M * (∑ k ∈ range n, e k) by positivity)
  have h₄ := mul_nonneg (show 0 ≤ 4*M by positivity) he
  unfold longRate driftRate
  linarith only [h₁,h₂,h₃,h₄]

/-- Every short return and every flight can use the common limiting form.
The number of arcs is charged, without reference to a long waiting time. -/
theorem short_block (hM : Real.exp 1 ≤ M) (hs : Period.Slow M ρ)
    {a : ℕ → Period} {b : ℕ → ℝ}
    (ha : ∀ k < n, Valid M (a k)) (hb : ∀ k ≤ n, Admissible M (b k))
    (hmove : ∀ k < n, |b (k+1) - b k| ≤ e k) (z : Pair) :
    Distortion (shortRate M * ρ * n + driftRate M * (∑ k ∈ range n, e k))
      (E (b 0) z) (E (b n) (product a ρ n z)) := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  have hl : 0 ≤ Period.lip M := by unfold Period.lip; positivity
  have hl' : 0 ≤ Period.transferLip M := by unfold Period.transferLip; positivity
  have he : 0 ≤ ∑ k ∈ range n, e k :=
    sum_nonneg (fun k hk => (abs_nonneg _).trans (hmove k (mem_range.mp hk)))
  have hmoves : ∑ k ∈ range n, ‖basic (b (k+1)) - basic (b k)‖ ≤ ∑ k ∈ range n, e k :=
    sum_le_sum (fun k hk => (basic_sub _ _).trans (hmove k (mem_range.mp hk)))
  have herr : ∑ k ∈ range n, ‖(a k).U ρ - 1‖ ≤ n * (M^3*ρ) := by
    refine (sum_le_sum (s := range n) (g := fun _ => M^3*ρ)
      (fun k hk => (ha k (mem_range.mp hk)).U_sub_one hM hs)).trans ?_
    simp
  have h := chain (n := n) (b := b) (B := fun k => basic (b k))
    (T := fun k => (a k).U ρ) (U := fun _ => 1)
    hm (fun k hk => near_basic (hb k hk)) (fun k hk => (ha k hk).U_norm hM hs)
    (fun _ _ => by rw [norm_one]; exact hm) (fun k hk => (ha k hk).area ρ)
    (fun _ _ _ => rfl) z
  refine h.mono (E_nonneg hm (hb _ (Nat.zero_le _)) _)
    (E_nonneg hm (hb n le_rfl) _) ?_
  have h₁ := mul_le_mul_of_nonneg_left herr (show 0 ≤ 64*M^5 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hmoves (show 0 ≤ 4*M by positivity)
  have h₃ := mul_nonneg
    (show 0 ≤ 64*M^5*Period.transferLip M + 4*M*Period.lip M by positivity) he
  unfold shortRate driftRate
  linarith only [h₁,h₂,h₃]

end Kirchhoff.Weights.Old
