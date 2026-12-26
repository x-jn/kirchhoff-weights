module

public import Weights.OldControl
public import Weights.OldPath

@[expose] public section

/-!
# One edge with distinct limiting orbits

A switch or a connecting edge consists of two half stays and one flight.
The two ideal families need not have the same mean. Their lengths and
the location of the flight play no role in the final constant.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.Products Gevrey.Averaging Cascade.PassiveTransfer
open Finset Real Period

variable {M r ρ : ℝ} {a p q : ℕ → Period} {e : ℕ → ℝ} {j k s t n f : ℕ}

def halfConst (M r : ℝ) :=
  2*M*Real.exp ((longRate M r + driftRate M)/2)

def flightConst (M : ℝ) :=
  2*M*Real.exp (shortRate M/2)

def edgeConst (M r : ℝ) := halfConst M r * (flightConst M * halfConst M r)

theorem segment_eq (a : ℕ → Period) (ρ : ℝ) (s n : ℕ) :
    segment (fun k => (a k).U ρ) s n = product (fun k => a (s+k)) ρ n := by
  unfold product
  have hs := segment_shift (fun k => (a k).U ρ) s 0 n
  rw [Nat.add_zero] at hs
  exact hs.symm

theorem half_control (hM : Real.exp 1 ≤ M) (hρ : Slow M ρ)
    (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ k < n, Valid M (a k)) (hp : ∀ k ≤ n, Valid M (p k))
    (hε : ∀ k < n, 0 ≤ e k)
    (hnear : ∀ k < n, Close (a k) (p k) (M*fade r n k + e k))
    (hmove : ∀ k < n, Close (p (k+1)) (p k) (e k))
    (he : ∑ k ∈ range n, e k ≤ 1) :
    Controlled (halfConst M r) (product a ρ n) := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  have h₀ : Admissible M (p 0).meanValue := (hp 0 (Nat.zero_le _)).2.mean_bounds
  have hn : Admissible M (p n).meanValue := (hp n le_rfl).2.mean_bounds
  have h := Controlled.of_distortion hm h₀ hn (long_block hM hρ hr hr' ha hp hε hnear hmove)
  refine h.mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have h₁ := mul_le_of_le_one_right (longRate_nonneg hm0 hr') (hρ.one hm)
  have h₂ := mul_le_of_le_one_right (driftRate_nonneg hm0) he
  linarith only [h₁,h₂]

theorem flight_control (hM : Real.exp 1 ≤ M) (hρ : Slow M ρ) (hn : n ≤ 1)
    (ha : ∀ k < n, Valid M (a k)) : Controlled (flightConst M) (product a ρ n) := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  have hb : Admissible M 1 := ⟨inv_le_one_of_one_le₀ hm, hm⟩
  have h := Controlled.of_distortion hm hb hb (short_block hM hρ (b := fun _ => 1)
    (e := fun _ => 0) ha (fun _ _ => hb) (fun _ _ => by simp))
  refine h.mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have h₀ := shortRate_nonneg hm0
  have h₁ := mul_le_of_le_one_right h₀ (hρ.one hm)
  have h₂ := mul_le_of_le_one_right (mul_nonneg h₀ hρ.1.le)
    (show (n:ℝ) ≤ 1 by exact_mod_cast hn)
  simp only [sum_const_zero, mul_zero, add_zero]
  linarith only [h₁,h₂]

theorem split_drift (e : ℕ → ℝ) (hs : s ≤ j) (ht : j ≤ t) :
    ∑ k ∈ range (t-s), e (s+k) = (∑ k ∈ range (j-s), e (s+k)) +
      ∑ k ∈ range (t-j), e (j+k) := by
  rw [show t-s = (j-s)+(t-j) by omega, sum_range_add]
  simp only [← Nat.add_assoc, Nat.add_sub_of_le hs]

theorem half_error (hε : ∀ k, s ≤ k → k < t → 0 ≤ e k)
    (he : ∑ k ∈ range (t-s), e (s+k) ≤ 1) (hs : s ≤ j) (ht : j ≤ t) :
    ∑ k ∈ range (j-s), e (s+k) ≤ 1 ∧ ∑ k ∈ range (t-j), e (j+k) ≤ 1 := by
  have hp (i w : ℕ) (hi : s ≤ i) (hw : w ≤ t) :
      0 ≤ ∑ k ∈ range (w-i), e (i+k) := by
    refine sum_nonneg fun k hk => hε _ (by omega) ?_
    have := mem_range.mp hk
    omega
  rw [split_drift e hs ht] at he
  exact ⟨(le_add_of_nonneg_right (hp _ _ hs le_rfl)).trans he,
    (le_add_of_nonneg_left (hp _ _ le_rfl ht)).trans he⟩

/-- Lemma 5.2(i) for any interval of one edge. The index f is the
source of the flight and may fall outside the interval. The hypotheses
for the two limiting orbits are needed only on their own clipped halves. -/
theorem single_edge (hM : Real.exp 1 ≤ M) (hρ : Slow M ρ)
    (hr : 0 ≤ r) (hr' : r < 1) (hst : s ≤ t)
    (ha : ∀ k, s ≤ k → k < t → Valid M (a k))
    (hp : ∀ k, s ≤ k → k ≤ clip s t f → Valid M (p k))
    (hq : ∀ k, clip s t (f+1) ≤ k → k ≤ t → Valid M (q k))
    (hε : ∀ k, s ≤ k → k < t → 0 ≤ e k)
    (he : ∑ k ∈ range (t-s), e (s+k) ≤ 1)
    (hleft : ∀ k, s ≤ k → k < t → k < f → Close (a k) (p k) (M*r^(f-k) + e k))
    (hright : ∀ k, s ≤ k → k < t → f < k → Close (a k) (q k) (M*r^(k-1-f) + e k))
    (hlmove : ∀ k, s ≤ k → k < t → k < f → Close (p (k+1)) (p k) (e k))
    (hrmove : ∀ k, s ≤ k → k < t → f < k → Close (q (k+1)) (q k) (e k)) :
    Controlled (edgeConst M r) (segment (fun k => (a k).U ρ) s (t-s)) := by
  let x := clip s t f
  let y := clip s t (f+1)
  have hm := (Real.exp_pos _).le.trans hM
  have hs : s ≤ x := (clip_between hst f).1
  have ht : y ≤ t := (clip_between hst _).2
  have hxy : x ≤ y := clip_mono s t (Nat.le_succ _)
  have hgap : y-x ≤ 1 := (clip_gap s t (Nat.le_succ f)).trans (by omega)
  have hl : Controlled (halfConst M r) (segment (fun k => (a k).U ρ) s (x-s)) := by
    rw [segment_eq]
    refine half_control (p := fun k => p (s+k)) (e := fun k => e (s+k))
      hM hρ hr hr' (fun k hk => ha _ (by omega) (by omega))
      (fun k hk => hp _ (by omega) (by omega)) (fun k hk => hε _ (by omega) (by omega))
      ?_ ?_ (half_error hε he hs (hxy.trans ht)).1
    · intro k hk
      have hf : s+k < f := by unfold x clip at hk; omega
      refine (hleft _ (Nat.le_add_right _ _) (by omega) hf).mono
        (add_le_add (mul_le_mul_of_nonneg_left (fade_bound hr hr'.le (.inr ?_)) hm) le_rfl)
      unfold x clip at *
      omega
    · intro k hk
      have hf : s+k < f := by unfold x clip at hk; omega
      rw [← Nat.add_assoc]
      exact hlmove _ (Nat.le_add_right _ _) (by omega) hf
  have hu : Controlled (halfConst M r) (segment (fun k => (a k).U ρ) y (t-y)) := by
    rw [segment_eq]
    refine half_control (p := fun k => q (y+k)) (e := fun k => e (y+k))
      hM hρ hr hr' (fun k hk => ha _ (by omega) (by omega))
      (fun k hk => hq _ (by omega) (by omega)) (fun k hk => hε _ (by omega) (by omega))
      ?_ ?_ (half_error hε he (hs.trans hxy) ht).2
    · intro k hk
      have hf : f < y+k := by unfold y clip at *; omega
      refine (hright _ (by omega) (by omega) hf).mono
        (add_le_add (mul_le_mul_of_nonneg_left (fade_bound hr hr'.le (.inl ?_)) hm) le_rfl)
      unfold y clip at *
      omega
    · intro k hk
      have hf : f < y+k := by unfold y clip at *; omega
      rw [← Nat.add_assoc]
      exact hrmove _ (by omega) (by omega) hf
  have hf : Controlled (flightConst M) (segment (fun k => (a k).U ρ) x (y-x)) := by
    rw [segment_eq]
    exact flight_control hM hρ hgap (fun k hk => ha _ (by omega) (by omega))
  rw [show t-s = (x-s+(y-x))+(t-y) by omega, segment_add, segment_add,
    show s+(x-s+(y-x))=y by omega, Nat.add_sub_of_le hs]
  exact hu.mul (hf.mul hl)

end Kirchhoff.Weights.Old
