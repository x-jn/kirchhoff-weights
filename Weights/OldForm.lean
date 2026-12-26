module

public import Kirchhoff.Cascade.PassiveTransfer
public import Kirchhoff.Gevrey.Averaging

@[expose] public section

/-!
# The old-mode quadratic form

For the unit-period transfer U at speed r, use the normalized difference
B = (U - I)/r. The form -det(z, B z) is exactly invariant under U.
The comparison below is uniform as r tends to zero. The norm on pairs
is the product norm and the scalar "sq" is the squared Euclidean norm.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.PassiveTransfer Gevrey.Averaging Real

variable {M b b' : ℝ} {A B U T : Op}

/-- Squared Euclidean size of a passive pair. -/
def sq (z : Pair) : ℝ := sizeSq z.1 z.2

theorem sq_nonneg (z : Pair) : 0 ≤ sq z := sizeSq_nonneg _ _

theorem norm_sq_le (z : Pair) : ‖z‖ ^ 2 ≤ sq z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq, sizeSq]
  rcases le_total |z.1| |z.2| with h|h
  · rw [max_eq_right h, sq_abs]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h, sq_abs]
    exact le_add_of_nonneg_right (by positivity)

/-- Uniform equivalence to the max norm. -/
theorem sq_le_norm_sq (z : Pair) : sq z ≤ 2 * ‖z‖ ^ 2 := by
  have hl : z.1 ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) _
  have hr : z.2 ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) _
  rw [sq, sizeSq, two_mul]
  exact add_le_add hl hr

theorem wedge_le (z w : Pair) : |Hill.wedge z w| ≤ 2 * ‖z‖ * ‖w‖ := by
  rw [Hill.wedge, ← Real.norm_eq_abs, two_mul, add_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add
    (mul_le_mul (norm_fst_le z) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le z) (norm_fst_le w) (norm_nonneg _) (norm_nonneg _))

/-- The area identity for all pairs, in the coordinates of the Hill equation. -/
def Area (T : Op) : Prop := ∀ z w : Pair, Hill.wedge (T z) (T w) = Hill.wedge z w

theorem area_transfer {c : ℝ → ℝ} (hc : Continuous c) (ρ s t : ℝ) :
    Area (transfer c ρ s t) := by
  intro z w
  have h : Hill.wedge (transfer c ρ s t z) (transfer c ρ s t w) =
      Hill.wedge (transfer c ρ s s z) (transfer c ρ s s w) :=
    area (solves hc ρ s z) (solves hc ρ s w) s t
  rw [transfer_self hc] at h
  exact h

/-- An inverse bound obtained from area preservation, without matrix inversion. -/
theorem Area.control (h : Area T) (hT : ‖T‖ ≤ M) (z : Pair) :
    ‖z‖ ≤ 2 * M * ‖T z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  let w : Pair := (-z.2, z.1)
  have hw : ‖w‖ = ‖z‖ := by simp [w, Prod.norm_def, max_comm]
  have hwz : Hill.wedge z w = sq z := by
    simp only [w, Hill.wedge, sq, sizeSq]
    ring
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  calc
    ‖z‖ * ‖z‖ = ‖z‖ ^ 2 := (pow_two _).symm
    _ ≤ sq z := norm_sq_le _
    _ = |Hill.wedge (T z) (T w)| := by rw [h z w, hwz, abs_of_nonneg (sq_nonneg z)]
    _ ≤ 2 * ‖T z‖ * ‖T w‖ := wedge_le _ _
    _ ≤ 2 * ‖T z‖ * (M * ‖w‖) :=
      mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT w) (by positivity)
    _ = _ := by rw [hw]; ring

def basic (b : ℝ) : Op := Hill.generator (fun _ => b) 0

theorem basic_apply (b : ℝ) (z : Pair) : basic b z = (z.2, -b * z.1) := rfl

theorem basic_bound (hM : 1 ≤ M) (hb : Admissible M b) : ‖basic b‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hM)
  intro z
  rw [basic_apply, Prod.norm_mk, norm_mul, norm_neg, Real.norm_eq_abs b,
    abs_of_pos (hb.pos hM)]
  exact max_le ((norm_snd_le _).trans (le_mul_of_one_le_left (norm_nonneg _) hM))
    (mul_le_mul hb.2 (norm_fst_le _) (norm_nonneg _) (zero_le_one.trans hM))

theorem basic_sub (b b' : ℝ) : ‖basic b - basic b'‖ ≤ |b-b'| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro z
  have he : (basic b - basic b') z = (0, -(b-b') * z.1) := by
    change basic b z - basic b' z = _
    ext <;> simp [basic_apply]
    ring
  rw [he, Prod.norm_mk, norm_zero, norm_mul, norm_neg, Real.norm_eq_abs (b-b')]
  exact max_le (by positivity) (mul_le_mul_of_nonneg_left (norm_fst_le _) (abs_nonneg _))

/-- Form of a normalized generator, including the limit at zero frequency. -/
def quad (B : Op) (z : Pair) : ℝ := -Hill.wedge z (B z)

@[simp] theorem quad_basic (b : ℝ) (z : Pair) : quad (basic b) z = energy b z.1 z.2 := by
  rw [quad, basic_apply, Hill.wedge, energy]
  ring

def normalized (U : Op) (r : ℝ) : Op := r⁻¹ • (U - 1)

theorem normalized_apply (U : Op) (r : ℝ) (z : Pair) :
    normalized U r z = r⁻¹ • (U z - z) := rfl

theorem quad_normalized (U : Op) (r : ℝ) (z : Pair) :
    quad (normalized U r) z = -r⁻¹ * Hill.wedge z (U z) := by
  rw [quad, normalized_apply]
  simp only [Hill.wedge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
  ring

theorem invariant (hU : Area U) (r : ℝ) (z : Pair) :
    quad (normalized U r) (U z) = quad (normalized U r) z := by
  rw [quad_normalized, quad_normalized, hU z (U z)]

theorem quad_move (A B : Op) (z : Pair) :
    |quad A z - quad B z| ≤ 2 * ‖A-B‖ * ‖z‖ ^ 2 := by
  have he : quad A z - quad B z = -Hill.wedge z ((A-B) z) := by
    change -Hill.wedge z (A z) - -Hill.wedge z (B z) = -Hill.wedge z (A z - B z)
    simp only [Hill.wedge, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [he, abs_neg]
  calc
    _ ≤ 2 * ‖z‖ * ‖(A-B) z‖ := wedge_le _ _
    _ ≤ 2 * ‖z‖ * (‖A-B‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left ((A-B).le_opNorm z) (by positivity)
    _ = _ := by ring

theorem quad_change (A : Op) (x y : Pair) :
    |quad A x - quad A y| ≤ 2 * ‖A‖ * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have he : quad A x - quad A y =
      -Hill.wedge (x-y) (A x) - Hill.wedge y (A (x-y)) := by
    rw [map_sub]
    simp only [quad, Hill.wedge, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [he, ← Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ 2 * ‖x-y‖ * ‖A x‖ + 2 * ‖y‖ * ‖A (x-y)‖ := add_le_add (wedge_le _ _) (wedge_le _ _)
    _ ≤ 2 * ‖x-y‖ * (‖A‖ * ‖x‖) + 2 * ‖y‖ * (‖A‖ * ‖x-y‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (A.le_opNorm _) (by positivity))
        (mul_le_mul_of_nonneg_left (A.le_opNorm _) (by positivity))
    _ = _ := by ring

/-- A first-order condition, checked for period transfers in OldPeriod. -/
def Near (M b : ℝ) (B : Op) : Prop :=
  Admissible M b ∧ 4 * M * ‖B - basic b‖ ≤ 1

theorem near_basic (hb : Admissible M b) : Near M b (basic b) :=
  ⟨hb, by simp⟩

theorem Near.bound (hB : Near M b B) (hM : 1 ≤ M) : ‖B‖ ≤ 2*M := by
  have h := hB.2
  have hl := mul_le_mul_of_nonneg_right hM (norm_nonneg (B-basic b))
  have hh := norm_add_le (B-basic b) (basic b)
  rw [sub_add_cancel] at hh
  linarith only [h, hl, hh, hM, basic_bound hM hB.1]

theorem Near.lower (hB : Near M b B) (hM : 1 ≤ M) (z : Pair) :
    sq z ≤ 2*M * quad B z := by
  have hm := zero_le_one.trans hM
  have h₀ : sq z ≤ M * quad (basic b) z := by
    rw [quad_basic]
    exact hB.1.le_energy hM _ _
  have h₁ := (abs_sub_le_iff.mp (quad_move B (basic b) z)).2
  have h₂ := mul_le_mul_of_nonneg_left h₁ hm
  have h₃ := mul_le_mul_of_nonneg_right hB.2 (sq_nonneg z)
  have h₄ := mul_le_mul_of_nonneg_left (norm_sq_le z)
    (show 0 ≤ 4*M*‖B-basic b‖ by positivity)
  linarith only [h₀, h₂, h₃, h₄]

theorem Near.nonneg (hB : Near M b B) (hM : 1 ≤ M) (z : Pair) : 0 ≤ quad B z :=
  nonneg_of_mul_nonneg_right ((sq_nonneg z).trans (hB.lower hM z)) (by linarith)

theorem Near.upper (hB : Near M b B) (hM : 1 ≤ M) (z : Pair) :
    quad B z ≤ 2*M * sq z := by
  have h₀ : quad (basic b) z ≤ M * sq z := by
    rw [quad_basic]
    exact hB.1.energy_le hM _ _
  have h₁ := (abs_sub_le_iff.mp (quad_move B (basic b) z)).1
  have hm := mul_le_mul_of_nonneg_right hM (norm_nonneg (B-basic b))
  have h₂ : 2 * ‖B-basic b‖ ≤ M := by linarith only [hm, hB.2, hM]
  have h₃ := mul_le_mul h₂ (norm_sq_le z) (show 0 ≤ ‖z‖ ^ 2 by positivity)
    (zero_le_one.trans hM)
  linarith only [h₀,h₁,h₃]


/-- A symmetric relative estimate at zero as well as at nonzero data. -/
theorem distortion_of_error {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : |y-x| ≤ r*x) (hb : |y-x| ≤ r*y) : Distortion r x y := by
  constructor
  · have h := (abs_sub_le_iff.mp hf).1
    linarith only [h, mul_le_mul_of_nonneg_right (Real.add_one_le_exp r) hx]
  · have h := (abs_sub_le_iff.mp hb).2
    linarith only [h, mul_le_mul_of_nonneg_right (Real.add_one_le_exp r) hy]

/-- Charge a change in the form only where it actually changes. -/
theorem change_form (hM : 1 ≤ M) (hA : Near M b A) (hB : Near M b' B) (z : Pair) :
    Distortion (4*M*‖B-A‖) (quad A z) (quad B z) := by
  apply distortion_of_error (hA.nonneg hM _) (hB.nonneg hM _)
  · refine (quad_move B A z).trans ?_
    have h := mul_le_mul_of_nonneg_left ((norm_sq_le z).trans (hA.lower hM z))
      (show 0 ≤ 2*‖B-A‖ by positivity)
    linarith only [h]
  · refine (quad_move B A z).trans ?_
    have h := mul_le_mul_of_nonneg_left ((norm_sq_le z).trans (hB.lower hM z))
      (show 0 ≤ 2*‖B-A‖ by positivity)
    linarith only [h]

theorem transfer_error (hM : 1 ≤ M) (hA : Near M b A)
    (hT : ‖T‖ ≤ M) (hU : ‖U‖ ≤ M) (z : Pair) :
    |quad A (T z) - quad A (U z)| ≤ 8 * M^2 * ‖T-U‖ * ‖z‖^2 := by
  have hm := zero_le_one.trans hM
  have hsum := add_le_add (T.le_of_opNorm_le hT z) (U.le_of_opNorm_le hU z)
  have hdiff : ‖T z - U z‖ ≤ ‖T-U‖ * ‖z‖ := (T-U).le_opNorm z
  calc
    _ ≤ 2 * ‖A‖ * (‖T z‖ + ‖U z‖) * ‖T z - U z‖ := quad_change _ _ _
    _ ≤ 2 * (2*M) * (M*‖z‖ + M*‖z‖) * (‖T-U‖ * ‖z‖) :=
      mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (hA.bound hM) (by norm_num))
          hsum (by positivity) (by positivity)) hdiff (by positivity) (by positivity)
    _ = _ := by ring

/-- Both directions for one actual transfer close to a preserving transfer. -/
theorem one_step (hM : 1 ≤ M) (hA : Near M b A)
    (hT : ‖T‖ ≤ M) (hU : ‖U‖ ≤ M) (ha : Area T)
    (hi : ∀ z, quad A (U z) = quad A z) (z : Pair) :
    Distortion (64 * M^5 * ‖T-U‖) (quad A z) (quad A (T z)) := by
  have hm := zero_le_one.trans hM
  have hx := hA.nonneg hM z
  have hy := hA.nonneg hM (T z)
  have hf : ‖z‖^2 ≤ 8*M^3*quad A z := by
    have h : 2*M ≤ 8*M^3 := by
      have h1 := mul_le_mul_of_nonneg_left (one_le_pow₀ hM (n := 2)) hm
      linarith only [h1,hm]
    exact ((norm_sq_le z).trans (hA.lower hM _)).trans (mul_le_mul_of_nonneg_right h hx)
  have hb : ‖z‖^2 ≤ 8*M^3*quad A (T z) := by
    calc
      _ ≤ (2 * M * ‖T z‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ha.control hT z) _
      _ = (2*M)^2 * ‖T z‖^2 := mul_pow _ _ _
      _ ≤ (2*M)^2 * (2*M * quad A (T z)) :=
        mul_le_mul_of_nonneg_left ((norm_sq_le _).trans (hA.lower hM _)) (by positivity)
      _ = _ := by ring
  have h := transfer_error hM hA hT hU z
  rw [hi z] at h
  apply distortion_of_error hx hy
  · refine h.trans ?_
    have h' := mul_le_mul_of_nonneg_left hf (show 0 ≤ 8*M^2*‖T-U‖ by positivity)
    linarith only [h']
  · refine h.trans ?_
    have h' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 8*M^2*‖T-U‖ by positivity)
    linarith only [h']

/-- Arbitrary finite products. The error of an individual step is taken in
the current form, and its change is charged at the target node. -/
theorem chain {n : ℕ} {b : ℕ → ℝ} {B U T : ℕ → Op}
    (hM : 1 ≤ M) (hB : ∀ k ≤ n, Near M (b k) (B k))
    (hT : ∀ k < n, ‖T k‖ ≤ M) (hU : ∀ k < n, ‖U k‖ ≤ M)
    (ha : ∀ k < n, Area (T k))
    (hi : ∀ k < n, ∀ z, quad (B k) (U k z) = quad (B k) z)
    (z : Pair) :
    Distortion
      (64*M^5*(∑ k ∈ Finset.range n, ‖T k-U k‖) +
        4*M*(∑ k ∈ Finset.range n, ‖B (k+1)-B k‖))
      (quad (B 0) z) (quad (B n) (Products.segment T 0 n z)) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, Products.segment_zero]
    exact Distortion.refl (quad (B 0) z)
  | succ n ih =>
    have hprev := ih (fun k hk => hB k (Nat.le_succ_of_le hk))
      (fun k hk => hT k (Nat.lt_succ_of_lt hk)) (fun k hk => hU k (Nat.lt_succ_of_lt hk))
      (fun k hk => ha k (Nat.lt_succ_of_lt hk)) (fun k hk => hi k (Nat.lt_succ_of_lt hk))
    have hn := Nat.lt_succ_self n
    have hcur := hB n hn.le
    have hstep := one_step hM hcur (hT n hn) (hU n hn) (ha n hn)
      (hi n hn) (Products.segment T 0 n z)
    have hchange := change_form hM hcur (hB (n+1) le_rfl) (T n (Products.segment T 0 n z))
    rw [Products.segment_succ, Nat.zero_add, Finset.sum_range_succ, Finset.sum_range_succ]
    convert (hprev.trans hstep).trans hchange using 1
    · ring
    · rfl

end Kirchhoff.Weights.Old
