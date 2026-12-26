module

public import Kirchhoff.Gevrey.ClippingBand

@[expose] public section

/-!
# Comparing two clipped bands

The two bands may use different scalar divisors. Both are assumed to
have bounded normalized subproducts. Telescoping then costs only the
number of factors, with no exponential in the waiting time.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Products Finset BandTransport
open scoped RealInnerProductSpace InnerProduct

variable {F G : ℕ → Op} {g d : ℕ → ℝ} {b K ε η : ℝ} {r n k : ℕ} {e x y : Plane}

theorem smul_diff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a c : ℝ) (u v : V) :
    ‖a • u - c • v‖ ≤ ‖a-c‖ * ‖u‖ + ‖c‖ * ‖u-v‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (c • u) _).trans
  rw [← sub_smul, ← smul_sub, norm_smul, norm_smul]

private theorem inv_diff {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    ‖a⁻¹ - c⁻¹‖ ≤ ‖a - c‖ := by
  have hap := zero_lt_one.trans_le ha
  have hcp := zero_lt_one.trans_le hc
  rw [show a⁻¹ - c⁻¹ = (c-a) / (a*c) by field_simp, norm_div, norm_sub_rev c a,
    Real.norm_of_nonneg (mul_pos hap hcp).le]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le ha hc)

private theorem inv_norm {a : ℝ} (ha : 1 ≤ a) : ‖a⁻¹‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ha))]
  exact inv_le_one_of_one_le₀ ha

theorem scaled_diff (hg : ∀ j, 1 ≤ g j) (hd : ∀ j, 1 ≤ d j) (j : ℕ)
    (hG : ‖scaled G d j‖ ≤ K) :
    ‖scaled F g j - scaled G d j‖ ≤ ‖F j - G j‖ + K * ‖g j - d j‖ := by
  have hgp := zero_lt_one.trans_le (hg j)
  have hdp := zero_lt_one.trans_le (hd j)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (scaled G g j) _).trans
    (add_le_add (norm_scaled_sub hg j) ?_)
  have he : scaled G g j - scaled G d j = ((d j - g j) / g j) • scaled G d j := by
    rw [scaled, scaled, ← sub_smul (g j)⁻¹ (d j)⁻¹ (G j),
      smul_smul ((d j - g j) / g j) (d j)⁻¹ (G j)]
    congr 1
    field_simp
  rw [he, norm_smul, norm_div, norm_sub_rev, Real.norm_of_nonneg hgp.le, mul_comm]
  exact mul_le_mul hG (div_le_self (norm_nonneg _) (hg j)) (by positivity)
    ((norm_nonneg _).trans hG)

/-- A common orientation and number of steps, with independent trial
matrices and independent divisors. The step errors need only hold on the
actual band. -/
structure Close (F G : ℕ → Op) (g d : ℕ → ℝ) (n : ℕ) (K ε η : ℝ) : Prop where
  hg : ∀ j, 1 ≤ g j
  hd : ∀ j, 1 ≤ d j
  left : ∀ i j, i+j ≤ n → ‖segment (scaled F g) i j‖ ≤ K
  right : ∀ i j, i+j ≤ n → ‖segment (scaled G d) i j‖ ≤ K
  step : ∀ j < n, ‖F j - G j‖ ≤ ε
  weight : ∀ j < n, ‖g j - d j‖ ≤ η
  eps : 0 ≤ ε
  eta : 0 ≤ η

def matrixError (K ε η : ℝ) : ℝ := K ^ 2 * (ε + K * η)

def valueError (b K ε η : ℝ) : ℝ :=
  headingConst b K * matrixError K ε η + K / b * η

namespace Close

variable (h : Close F G g d n K ε η)

include h

theorem one_le : 1 ≤ K := by simpa using h.left 0 0 (by omega)

theorem nonneg : 0 ≤ K := zero_le_one.trans h.one_le

theorem left_block (hk : k ≤ n) : ‖block F g k‖ ≤ K := h.left 0 k (by omega)

theorem right_block (hk : k ≤ n) : ‖block G d k‖ ≤ K := h.right 0 k (by omega)

theorem matrixError_nonneg : 0 ≤ matrixError K ε η :=
  mul_nonneg (sq_nonneg _) (add_nonneg h.eps (mul_nonneg h.nonneg h.eta))

theorem valueError_nonneg (hb : 0 < b) : 0 ≤ valueError b K ε η := by
  have hK := h.nonneg
  have hm := h.matrixError_nonneg
  have hη := h.eta
  unfold valueError headingConst
  positivity

theorem scaled_bound (hj : k < n) :
    ‖scaled F g k - scaled G d k‖ ≤ ε + K * η := by
  have hG : ‖scaled G d k‖ ≤ K := by
    simpa [segment_succ] using h.right k 1 (by omega)
  exact (scaled_diff h.hg h.hd k hG).trans
    (add_le_add (h.step k hj) (mul_le_mul_of_nonneg_left (h.weight k hj) h.nonneg))

/-- Both normalized subproducts are bounded before comparing them. -/
theorem segment_diff (hk : r+k ≤ n) :
    ‖segment (scaled F g) r k - segment (scaled G d) r k‖ ≤ k * matrixError K ε η := by
  rw [segment_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range k, matrixError K ε η := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      have h₁ := h.right (r+j+1) (k-(j+1)) (by omega)
      have h₂ := h.scaled_bound (show r+j < n by omega)
      have h₃ := h.left r j (by omega)
      have hK := h.nonneg
      have hε := h.eps
      have hη := h.eta
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul h₁ h₂ (norm_nonneg _) hK)) h₃ (norm_nonneg _) (by positivity)).trans_eq ?_
      unfold matrixError
      ring
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem block_diff (hk : k ≤ n) :
    ‖block F g k - block G d k‖ ≤ n * matrixError K ε η :=
  (h.segment_diff (r := 0) (k := k) (by omega)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) h.matrixError_nonneg)

theorem inv_divisor_diff (hk : r+k ≤ n) :
    ‖(divisor g r k)⁻¹ - (divisor d r k)⁻¹‖ ≤ k * η := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := (inv_diff (h.hg (r+k)) (h.hd (r+k))).trans (h.weight _ (by omega))
    have h₂ := inv_norm (divisor_prefix (r := r) (n := k) h.hg).1
    have h₃ := inv_norm (h.hd (r+k))
    rw [divisor_succ, divisor_succ, mul_inv_rev, mul_inv_rev, Nat.cast_succ, add_mul, one_mul,
      add_comm ((k : ℝ) * η)]
    exact (smul_diff (g (r+k))⁻¹ (d (r+k))⁻¹ (divisor g r k)⁻¹ (divisor d r k)⁻¹).trans
      (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans h₁)
        ((mul_le_of_le_one_left (norm_nonneg _) h₃).trans (ih (by omega))))

theorem ratio_diff (hk : k ≤ n) :
    ‖ratio g n k - ratio d n k‖ ≤ n * η := by
  rw [ratio_suffix h.hg hk, ratio_suffix h.hd hk]
  exact (h.inv_divisor_diff (r := k) (k := n-k) (by omega)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n k)) h.eta)

theorem transport_diff (hk : k ≤ n) :
    ‖transport F g n k - transport G d n k‖ ≤
      n * (matrixError K ε η + K * η) := by
  have ht := ratio_bounds h.hd hk
  have ht' : ‖ratio d n k‖ ≤ 1 := by rw [Real.norm_of_nonneg ht.1]; exact ht.2
  have hη := h.eta
  refine (smul_diff _ _ _ _).trans ((add_le_add
    (mul_le_mul (h.ratio_diff hk) (h.left_block hk) (norm_nonneg _) (by positivity))
    ((mul_le_of_le_one_left (norm_nonneg _) ht').trans (h.block_diff hk))).trans_eq ?_)
  ring

theorem z_diff (hb : 0 < b) (he : ‖e‖ = 1) :
    ‖z b (block F g n) e - z b (block G d n) e‖ ≤
      (b ^ 2)⁻¹ * (n * matrixError K ε η) :=
  (z_lipschitz hb he _ _).trans
    (mul_le_mul_of_nonneg_left (h.block_diff le_rfl) (by positivity))

theorem heading_diff (hb : 0 < b) (he : ‖e‖ = 1) :
    ‖heading b (block F g n) e - heading b (block G d n) e‖ ≤
      headingConst b K * (n * matrixError K ε η) := by
  have hK := h.nonneg
  exact (heading_lipschitz hb he (h.left_block le_rfl) _).trans
    (mul_le_mul_of_nonneg_left (h.block_diff le_rfl) (by unfold headingConst; positivity))

theorem perp_diff (hb : 0 < b) (he : ‖e‖ = 1) :
    ‖perp (shear b (block F g n) e) e - perp (shear b (block G d n) e) e‖ ≤
      headingConst b K * (n * matrixError K ε η) := by
  have hK := h.nonneg
  exact (perp_lipschitz hb he (h.left_block le_rfl) _).trans
    (mul_le_mul_of_nonneg_left (h.block_diff le_rfl) (by unfold headingConst; positivity))

theorem projection_diff (hb : 0 < b) (he : ‖e‖ = 1)
    (hx : x ∈ line (shear b (block F g n) e) e)
    (hy : y ∈ line (shear b (block G d n) e) e) :
    |perp (shear b (block F g n) e) e (x-y)| ≤
      headingConst b K * (n * matrixError K ε η) * ‖y‖ := by
  have hK := h.nonneg
  exact (Clipping.projection_diff hb he (h.left_block le_rfl) hx hy).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.block_diff le_rfl) (by unfold headingConst; positivity))
      (norm_nonneg _))

theorem transport_z_diff (hb : 0 < b) (he : ‖e‖ = 1) (hk : k ≤ n) :
    ‖transport F g n k (z b (block F g n) e) -
      transport G d n k (z b (block G d n) e)‖ ≤ n * valueError b K ε η := by
  have hK := h.nonneg
  have hm := h.matrixError_nonneg
  have hη := h.eta
  refine (apply_diff _ _ _ _).trans ((add_le_add
    (mul_le_mul (transport_bound h.hg hk (h.left_block hk)) (h.z_diff hb he) (norm_nonneg _) hK)
    (mul_le_mul (h.transport_diff hk) (norm_z hb _ _) (norm_nonneg _)
      (by positivity))).trans_eq ?_)
  unfold valueError headingConst
  ring

theorem path_diff (hb : 0 < b) (he : ‖e‖ = 1) (hk : k ≤ n) (x y : Plane) :
    ‖path b F g n e x k - path b G d n e y k‖ ≤
      K / b * ‖x-y‖ + ‖y‖ * (n * valueError b K ε η) := by
  have hK := h.nonneg
  have h₁ := projection_bound he (x-y)
  rw [inner_sub_right] at h₁
  have h₂ : ‖transport F g n k (z b (block F g n) e)‖ ≤ K / b := by
    rw [div_eq_mul_inv]
    exact ((transport F g n k).le_opNorm _).trans
      (mul_le_mul (transport_bound h.hg hk (h.left_block hk)) (norm_z hb _ _) (norm_nonneg _) hK)
  rw [mul_comm (K/b)]
  exact (smul_diff _ _ _ _).trans (add_le_add (mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (projection_bound he y) (h.transport_z_diff hb he hk) (norm_nonneg _) (norm_nonneg _)))

/-- A linear bound for the entire band, including the retained endpoint.
No lower bound on the full normalized row appears in the comparison. -/
theorem fill_diff (hb : 0 < b) (hbK : b ≤ K) (he : ‖e‖ = 1) (hk : k ≤ n) (x y : Plane) :
    ‖fill b F g n e x k - fill b G d n e y k‖ ≤
      K / b * ‖x-y‖ + ‖y‖ * (n * valueError b K ε η) := by
  rcases hk.eq_or_lt with rfl | hk'
  · have hv := h.valueError_nonneg hb
    rw [fill_end, fill_end]
    exact (le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hb).mpr hbK)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [fill_of_lt hk', fill_of_lt hk']
    exact h.path_diff hb he hk x y

end Close

end Kirchhoff.Cascade.Clipping
