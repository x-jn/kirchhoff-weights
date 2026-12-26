module

public import Kirchhoff.Gevrey.ShiftCompareOrders
public import Kirchhoff.Gevrey.Necessary

@[expose] public section

/-!
# Preservation of the exact set of weighted radii

For each time on the smooth strip and each nonnegative weight sequence
the initial weighted energy is summable precisely when the energy at
that time is summable with the identical weight. The comparison constant
can depend on the time. No uniform estimate at the terminal time is used.
-/

noncomputable section
namespace Kirchhoff

open Real Set Filter MeasureTheory

namespace Necessary.Flow.Valid

variable {X : Flow} {T t : ℝ}

/-- The scalar energy uses the instantaneous stiffness. Its growth in both
time directions is bounded by the same factor at all frequencies. -/
theorem y_comparison (h : X.Valid T) (ht : t ∈ Ico 0 T) :
    ∃ B > 0, ∀ n : ℕ, X.y n t ≤ B * X.y n 0 ∧ X.y n 0 ≤ B * X.y n t := by
  have hi : Icc 0 t ⊆ Ico 0 T := fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hz : ContinuousOn X.z (Icc 0 t) := fun _ hu =>
    (h.dz _ (hi hu)).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  refine ⟨exp (C*t), exp_pos _, ?_⟩
  intro n
  let Y (u : ℝ) := X.y n u
  let Z (u : ℝ) := X.z u * freq n ^ 2 * X.q n u ^ 2
  have hb (u : ℝ) (hu : u ∈ Icc 0 t) : |Z u| ≤ C * Y u := by
    have hv := hC u hu
    rw [Real.norm_eq_abs] at hv
    rw [show Z u = X.z u * (freq n ^ 2 * X.q n u ^ 2) by unfold Z; ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ freq n ^ 2 * X.q n u ^ 2)]
    exact mul_le_mul hv ((le_add_of_nonneg_left (sq_nonneg _)).trans (h.e_le_y n (hi hu)))
      (by positivity) ((abs_nonneg _).trans hv)
  have hd (A u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivWithinAt (fun v => exp (A*v) * Y v)
        (exp (A*u) * (A * Y u + Z u)) (Icc 0 t) u := by
    apply (((((hasDerivAt_id' u).const_mul A).exp).hasDerivWithinAt).mul
      ((h.y_deriv n (hi hu)).mono Icc_subset_Ici_self)).congr_deriv
    unfold Y Z
    ring
  have hfor : AntitoneOn (fun v => exp (-C*v) * Y v) (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun u => exp (-C*u) * (-C * Y u + Z u)) (convex_Icc ..)
      (fun _ hu => (hd _ _ hu).continuousWithinAt)
      (fun _ hu => (hd _ _ (interior_subset hu)).mono interior_subset)
      (fun u hu => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by
        linarith only [(abs_le.mp (hb u (interior_subset hu))).2]))
  have hrev : MonotoneOn (fun v => exp (C*v) * Y v) (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun u => exp (C*u) * (C * Y u + Z u)) (convex_Icc ..)
      (fun _ hu => (hd _ _ hu).continuousWithinAt)
      (fun _ hu => (hd _ _ (interior_subset hu)).mono interior_subset)
      (fun u hu => mul_nonneg (exp_pos _).le (by
        linarith only [(abs_le.mp (hb u (interior_subset hu))).1]))
  have h₀ := left_mem_Icc.mpr ht.1
  have h₁ := right_mem_Icc.mpr ht.1
  have hp := hfor h₀ h₁ ht.1
  have hq := hrev h₀ h₁ ht.1
  simp only [mul_zero, exp_zero, one_mul, neg_mul, exp_neg] at hp hq
  exact ⟨(inv_mul_le_iff₀ (exp_pos _)).mp hp, hq⟩

theorem e_comparison (h : X.Valid T) (ht : t ∈ Ico 0 T) :
    ∃ B > 0, ∀ n : ℕ, X.e n t ≤ B * X.e n 0 ∧ X.e n 0 ≤ B * X.e n t := by
  obtain ⟨D,hD,hcmp⟩ := h.y_comparison ht
  have hupper (n : ℕ) (v : ℝ) (hv : v ∈ Ico 0 T) : X.y n v ≤ X.C * X.e n v := by
    unfold y e
    linarith only [le_mul_of_one_le_left (sq_nonneg (X.p n v)) h.C_ge,
      mul_le_mul_of_nonneg_right (h.upper v hv)
        (mul_nonneg (sq_nonneg (freq n)) (sq_nonneg (X.q n v)))]
  refine ⟨D * X.C, mul_pos hD (zero_lt_one.trans_le h.C_ge), ?_⟩
  intro n
  rw [mul_assoc, mul_assoc]
  exact ⟨(h.e_le_y n ht).trans ((hcmp n).1.trans
    (mul_le_mul_of_nonneg_left (hupper n _ h.zero) hD.le)),
    (h.e_le_y n h.zero).trans ((hcmp n).2.trans
    (mul_le_mul_of_nonneg_left (hupper n _ ht) hD.le))⟩

end Necessary.Flow.Valid

namespace Gevrey.Scale

variable {T t t' : ℝ} {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

/-- A nonnegative energy weight can be arbitrary on the integer spectrum. -/
def WeightedData (W : ℕ → ℝ) (f g : ℝ → ℝ) : Prop :=
  Summable (fun n => W n * (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2))

/-- Exact membership is preserved for each weight on the whole smooth interval. -/
theorem weighted_iff (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T)
    {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n) :
    WeightedData W (u t) (velocity u t) ↔ WeightedData W u₀ u₁ := by
  let X := Necessary.Flow.physical T u
  have hv : X.Valid T := Necessary.valid hu (ht.1.trans_lt ht.2)
  obtain ⟨D,_,hcmp⟩ := hv.e_comparison ht
  have h₀ (n : ℕ) : freq n ^ 2 * coeff u₀ n ^ 2 + coeff u₁ n ^ 2 = X.e n 0 := by
    have hq : coeff (u 0) n = coeff u₀ n :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx =>
        congrArg (fun z => z * sine n x) (hu.initial x (Ioo_subset_Icc_self hx)).1
    have hp : coeff (velocity u 0) n = coeff u₁ n :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx =>
        congrArg (fun z => z * sine n x) (hu.initial x (Ioo_subset_Icc_self hx)).2
    simp only [X, Necessary.Flow.e, Necessary.Flow.physical, hq, hp, add_comm (coeff u₁ n ^ 2)]
  have h₁ (n : ℕ) :
      freq n ^ 2 * coeff (u t) n ^ 2 + coeff (velocity u t) n ^ 2 = X.e n t :=
    add_comm _ _
  have transfer (a b : ℝ) (h : ∀ n, X.e n a ≤ D * X.e n b)
      (hs : Summable (fun n => W n * X.e n b)) :
      Summable (fun n => W n * X.e n a) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (hW n) (X.e_nonneg n a)) _
      (hs.mul_left D)
    intro n
    rw [mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (h n) (hW n)
  simp only [WeightedData, h₀, h₁]
  exact ⟨transfer _ _ (fun n => (hcmp n).2), transfer _ _ (fun n => (hcmp n).1)⟩

theorem phiData_iff_initial (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) (p r : ℝ) :
    PhiData p r (u t) (velocity u t) ↔ PhiData p r u₀ u₁ :=
  weighted_iff hu ht (W := fun n => exp (2*r*phi p (freq n))) (fun _ => (exp_pos _).le)

theorem gevreyData_iff_initial (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) (s r : ℝ) :
    GevreyData s r (u t) (velocity u t) ↔ GevreyData s r u₀ u₁ :=
  weighted_iff hu ht (W := fun n => exp (2*r*freq n ^ (1/s:ℝ))) (fun _ => (exp_pos _).le)

/-- No change at the critical radius is possible between two preterminal times. -/
theorem radii_eq (hu : SmoothSolution u T u₀ u₁)
    (ht : t ∈ Ico 0 T) (ht' : t' ∈ Ico 0 T) (p : ℝ) :
    {r : ℝ | 0 < r ∧ PhiData p r (u t) (velocity u t)} =
    {r : ℝ | 0 < r ∧ PhiData p r (u t') (velocity u t')} := by
  ext r
  simp only [mem_ofPred_eq, phiData_iff_initial hu ht, phiData_iff_initial hu ht']

#print axioms Necessary.Flow.Valid.e_comparison
#print axioms weighted_iff
#print axioms phiData_iff_initial
#print axioms gevreyData_iff_initial
#print axioms radii_eq

end Gevrey.Scale

end Kirchhoff
