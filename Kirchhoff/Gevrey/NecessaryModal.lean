module

public import Kirchhoff.Gevrey.NecessaryModalOscillator

@[expose] public section

/-!
# Two-time estimates for classical solutions

The logarithmic estimate has the endpoint correction at both ends.
The coarser estimate absorbs its variation by the integrated moment.
The final result uses the short-time Gronwall inequality only on the
last part of the interval.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter
open scoped Topology

variable {X : Flow} {T t : ℝ}

namespace Valid

private theorem control (h : X.Valid T) (ht : t ∈ Ico 0 T) {f g : ℝ → ℝ} {a : ℝ}
    (hd : ∀ u ∈ Icc 0 t, HasDerivWithinAt f (g u) (Ici 0) u)
    (hb : ∀ u ∈ Icc 0 t, g u ≤ X.M2 u * a) :
    f t ≤ f 0 + X.F t * a := by
  have hi : Icc 0 t ⊆ Ico 0 T := fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hder (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivWithinAt (fun v => f v - X.F v * a) (g u - X.M2 u * a) (Icc 0 t) u :=
    ((hd _ hu).fun_sub ((h.F_deriv (hi hu)).mul_const a)).mono Icc_subset_Ici_self
  have ha : AntitoneOn (fun v => f v - X.F v * a) (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => g u - X.M2 u * a) (convex_Icc ..)
      (fun _ hu => (hder _ hu).continuousWithinAt)
      (fun _ hu => (hder _ (interior_subset hu)).mono interior_subset)
      (fun _ hu => sub_nonpos.mpr (hb _ (interior_subset hu)))
  have he := ha (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  dsimp only at he
  rw [h.F_zero, zero_mul, sub_zero] at he
  exact sub_le_iff_le_add.mp he

theorem endpoint_variation (h : X.Valid T) (ht : t ∈ Ico 0 T) :
    |X.b t| ≤ |X.b 0| + X.F t := by
  have hi : Icc 0 t ⊆ Ico 0 T := fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hb (u : ℝ) (hu : u ∈ Icc 0 t) : |X.correction 0 u| ≤ X.M2 u :=
    h.correction_bound (hi hu) (by norm_num)
  have hp := h.control ht (a := 1) (g := X.correction 0)
    (fun _ hu => h.b_deriv (hi hu)) (fun u hu => by simpa using (abs_le.mp (hb u hu)).2)
  have hm := h.control ht (a := 1) (g := fun v => -X.correction 0 v)
    (fun _ hu => (h.b_deriv (hi hu)).neg) (fun u hu => by
      rw [mul_one, neg_le]; exact (abs_le.mp (hb u hu)).1)
  simp only [mul_one, Pi.neg_apply] at hp hm
  rw [abs_le]
  constructor <;> linarith only [hp, hm, le_abs_self (X.b 0), neg_le_abs (X.b 0)]

theorem corrected_growth (h : X.Valid T) {n : ℕ} (ht : t ∈ Ico 0 T) (he : 0 < X.e n t) :
    log (X.D n t) ≤ log (X.D n 0) + (|X.b 0| + |X.b t| + X.F t) / (2 * freq n) := by
  have hi : Icc 0 t ⊆ Ico 0 T := fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hp (u : ℝ) (hu : u ∈ Icc 0 t) : 0 < X.e n u := by
    have hh := he.trans_le (h.short n (hi hu) ht hu.2)
    exact pos_of_mul_pos_left hh (Real.exp_pos _).le
  have ha := h.control ht (a := 1 / (2 * freq n))
    (g := fun u => X.correction (X.angleCos n u) u * X.ratio n u)
    (fun _ hu => h.corrected_deriv (hi hu) (hp _ hu)) (fun u hu => by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (h.correction_bound (hi hu) (h.angle_abs (hi hu) (hp _ hu)))
        (h.ratio_abs (hi hu) (hp _ hu)) (abs_nonneg _) (h.nonneg (hi hu)))
  have hb (u : ℝ) (hu : u ∈ Icc 0 t) : |X.b u * X.ratio n u| ≤ |X.b u| * (1 / (2 * freq n)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.ratio_abs (hi hu) (hp _ hu)) (abs_nonneg _)
  unfold correctedLog at ha
  rw [← mul_one_div]
  linarith only [ha, (abs_le.mp (hb t (right_mem_Icc.mpr ht.1))).1,
    (abs_le.mp (hb 0 (left_mem_Icc.mpr ht.1))).2]

theorem sharp_bound (h : X.Valid T) (n : ℕ) (ht : t ∈ Ico 0 T) :
    X.e n t ≤ X.C * X.e n 0 * exp ((|X.b 0| + |X.b t| + X.F t) / (2 * freq n)) := by
  have hC := zero_lt_one.trans_le h.C_ge
  have he := X.e_nonneg n 0
  rcases (X.e_nonneg n t).eq_or_lt with hz|hp
  · rw [← hz]
    positivity
  have hp₀ := pos_of_mul_pos_left (hp.trans_le (h.short n h.zero ht ht.1)) (Real.exp_pos _).le
  have hh := Real.exp_le_exp.mpr (h.corrected_growth ht hp)
  rw [Real.exp_log (h.D_pos ht hp), Real.exp_add, Real.exp_log (h.D_pos h.zero hp₀)] at hh
  apply (h.D_comparison n ht).1.trans
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right
    (h.D_comparison n h.zero).2 (Real.exp_pos _).le)) (Real.sqrt_nonneg _)).trans
  rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt hC.le]

theorem coarse_bound (h : X.Valid T) (n : ℕ) (ht : t ∈ Ico 0 T) :
    X.e n t ≤ X.C * X.e n 0 * exp ((|X.b 0| + X.F t) / freq n) := by
  apply (h.sharp_bound n ht).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (zero_le_one.trans h.C_ge) (X.e_nonneg n 0))
  rw [Real.exp_le_exp, div_le_div_iff₀ (mul_pos (by norm_num) (freq_pos _)) (freq_pos _)]
  linarith only [mul_le_mul_of_nonneg_right (h.endpoint_variation ht) (freq_pos n).le]

theorem mode_bound (h : X.Valid T) : X.ModeBound T :=
  ⟨fun n _ ht => h.sharp_bound n ht, fun n _ ht => h.coarse_bound n ht,
    fun _ ht => h.endpoint_bound ht⟩

/-- Split the comparison interval at T-d. The same bound applies when
the observation time precedes the splitting time. -/
theorem two_time (h : X.Valid T) {d : ℝ} (hd : 0 < d) (hdT : d < T) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    X.e n t ≤ X.C * X.e n 0 * exp ((|X.b 0| + X.F (T-d)) / freq n + (X.C-1) * freq n * d) := by
  have ht' : T-d ∈ Ico 0 T := ⟨(sub_pos.mpr hdT).le, sub_lt_self T hd⟩
  have hC := zero_le_one.trans h.C_ge
  have hc := sub_nonneg.mpr h.C_ge
  have hf := freq_pos n
  have hh := X.e_nonneg n 0
  rcases le_total t (T-d) with ha|ha
  · apply (h.coarse_bound n ht).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact div_le_div_of_nonneg_right (add_le_add_right (h.F_mono ht ht' ha) _) hf.le
  · apply (h.short n ht' ht ha).trans
    rw [Real.exp_add, ← mul_assoc]
    apply mul_le_mul (h.coarse_bound n ht') _ (Real.exp_pos _).le (by positivity)
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht.2]) (by positivity)

#print axioms mode_bound
#print axioms two_time

end Valid

end Kirchhoff.Necessary.Flow
