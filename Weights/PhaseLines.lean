module

public import Kirchhoff.Cascade.Directions

@[expose] public section

/-!
# Normalization and decay of prepared lines

Transfers have outer-to-inner order. A future band uses the adjugates
in reverse order. The divisor function is one on elliptic returns and
on flights. Each path has its own divisor function.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade.Directions Cascade.Products Finset
open scoped RealInnerProductSpace InnerProduct

variable {T U : ℕ → Op} {g h : ℕ → ℝ} {B c ξ : ℝ} {e : Plane} {N k : ℕ}

/-- Real product estimates on an actual path, including its subsegments. -/
def ScaledBound (T : ℕ → Op) (g : ℕ → ℝ) (N : ℕ) (B : ℝ) : Prop :=
  ∀ i j, i + j ≤ N → ‖segment (scaled T g) i j‖ ≤ B

/-- The full band expands a fixed dual direction. -/
def Pull (T : ℕ → Op) (g : ℕ → ℝ) (N : ℕ) (e : Plane) (c : ℝ) : Prop :=
  c * divisor g 0 N ≤ ‖((segment T 0 N)†) e‖

/-- The vector at the k-th node, normalized at the inner end. -/
def prepared (T : ℕ → Op) (N : ℕ) (e : Plane) (k : ℕ) : Plane :=
  segment T 0 k (zStar (segment T 0 N) e)

@[simp] theorem prepared_zero (T : ℕ → Op) (N : ℕ) (e : Plane) :
    prepared T N e 0 = zStar (segment T 0 N) e := by
  rw [prepared, segment_zero]
  rfl

@[simp] theorem prepared_end (T : ℕ → Op) (N : ℕ) (e : Plane) :
    prepared T N e N = axis (segment T 0 N) e := rfl

theorem prepared_empty (T : ℕ → Op) (he : ‖e‖ = 1) :
    prepared T 0 e 0 = e := by
  rw [prepared_zero, segment_zero, (empty_band he).1]

theorem prepared_step (T : ℕ → Op) (N : ℕ) (e : Plane) (k : ℕ) :
    prepared T N e (k+1) = T k (prepared T N e k) := by
  rw [prepared, segment_succ, Nat.zero_add]
  rfl

theorem prepared_normed (hd : ∀ j, (T j).det = 1) (he : ‖e‖ = 1) (N : ℕ) :
    ⟪e, prepared T N e N⟫ = 1 :=
  normalized (pull_ne_zero (segment_det_one hd 0 N) he)

theorem divisor_add (g : ℕ → ℝ) (r n m : ℕ) :
    divisor g r (n+m) = divisor g r n * divisor g (r+n) m := by
  unfold divisor
  rw [prod_range_add]
  simp only [Nat.add_assoc]

theorem divisor_split (g : ℕ → ℝ) (hk : k ≤ N) :
    divisor g 0 N = divisor g 0 k * divisor g k (N-k) := by
  simpa only [Nat.zero_add, Nat.add_sub_of_le hk] using divisor_add g 0 k (N-k)

theorem ScaledBound.segment_le (hb : ScaledBound T g N B) (hg : ∀ j, 1 ≤ g j)
    (r n : ℕ) (hr : r+n ≤ N) :
    ‖segment T r n‖ ≤ B * divisor g r n := by
  have hh := hb r n hr
  rwa [segment_scaled, norm_normalize (divisor_pos hg r n),
    div_le_iff₀ (divisor_pos hg r n)] at hh

theorem Pull.positive (hp : Pull T g N e c) (hg : ∀ j, 1 ≤ g j) (hc : 0 < c) :
    0 < ‖((segment T 0 N)†) e‖ :=
  (mul_pos hc (divisor_pos hg 0 N)).trans_le hp

theorem Pull.zStar_le (hp : Pull T g N e c) (hg : ∀ j, 1 ≤ g j) (hc : 0 < c) :
    ‖zStar (segment T 0 N) e‖ ≤ (c * divisor g 0 N)⁻¹ := by
  rw [norm_zStar]
  exact inv_anti₀ (mul_pos hc (divisor_pos hg 0 N)) hp

/-- Lines (ii), with the full product of the remaining multipliers. -/
theorem prepared_bound (hg : ∀ j, 1 ≤ g j) (hc : 0 < c)
    (hb : ScaledBound T g N B) (hp : Pull T g N e c) (hk : k ≤ N) :
    ‖prepared T N e k‖ ≤ B/c * (divisor g k (N-k))⁻¹ := by
  have hseg := hb.segment_le hg 0 k (by omega)
  refine ((segment T 0 k).le_opNorm _).trans ((mul_le_mul hseg (hp.zStar_le hg hc)
    (norm_nonneg _) ((norm_nonneg _).trans hseg)).trans_eq ?_)
  have h₁ := divisor_pos hg 0 k
  have h₂ := divisor_pos hg k (N-k)
  rw [divisor_split g hk]
  field_simp

/-- The exact inversion identity avoids comparing the two products of
multipliers in the stability estimate. -/
theorem inversion_norm (x y : Plane) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖(‖x‖^2)⁻¹ • x - (‖y‖^2)⁻¹ • y‖ = ‖x-y‖ / (‖x‖*‖y‖) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

theorem zStar_change {P Q : Op} (he : ‖e‖ = 1)
    (hp : 0 < ‖(P†) e‖) (hq : 0 < ‖(Q†) e‖) :
    ‖zStar P e - zStar Q e‖ ≤ ‖P - Q‖ / (‖(P†) e‖ * ‖(Q†) e‖) := by
  rw [zStar, zStar, inversion_norm _ _ hp hq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hn : ‖(P-Q)†‖ = ‖P-Q‖ := LinearIsometryEquiv.norm_map _ _
  have hh := ((P-Q)†).le_opNorm e
  rwa [hn, he, mul_one, map_sub] at hh

def perturbCost (B : ℝ) := B^2 * Real.exp B

theorem perturbCost_pos (hB : 0 < B) : 0 < perturbCost B := by
  unfold perturbCost
  positivity

/-- Expanding with respect to a single comparison path is enough. -/
theorem segment_change_small (hB : 0 ≤ B) (hg : ∀ j, 1 ≤ g j)
    (hb : ScaledBound T g N B) (hs : ∑ j ∈ range N, ‖U j - T j‖ ≤ ξ)
    (hs' : ξ ≤ 1) (hk : k ≤ N) :
    ‖segment U 0 k - segment T 0 k‖ ≤ perturbCost B * ξ * divisor g 0 k := by
  have h := scaled_perturbation hB hg hb hs hk
  rw [← smul_sub (divisor g 0 k)⁻¹ (segment U 0 k) (segment T 0 k),
    norm_normalize (divisor_pos hg 0 k)] at h
  rw [← div_le_iff₀ (divisor_pos hg 0 k)]
  have hx : 0 ≤ ξ := le_trans (sum_nonneg fun _ _ => norm_nonneg _) hs
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(B*ξ)))
    (Real.exp_pos (B*ξ)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₁
  have h₂ := Real.exp_le_exp.mpr (mul_le_of_le_one_right hB hs')
  calc
    _ ≤ B * (Real.exp (B * ξ) - 1) := h
    _ ≤ B * (Real.exp (B * ξ) * (B*ξ)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      linarith
    _ ≤ B * (Real.exp B * (B*ξ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hB hx)) hB
    _ = perturbCost B * ξ := by rw [perturbCost]; ring

theorem zStar_change_scaled (he : ‖e‖ = 1)
    (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j) (hc : 0 < c)
    (hp : Pull T g N e c) (hq : Pull U h N e c)
    (hPQ : ‖segment T 0 N - segment U 0 N‖ ≤ ξ * divisor h 0 N) :
    ‖zStar (segment T 0 N) e - zStar (segment U 0 N) e‖ ≤
      ξ / (c^2 * divisor g 0 N) := by
  have hd := divisor_pos hg 0 N
  have hd' := divisor_pos hh 0 N
  have htop := (norm_nonneg _).trans hPQ
  refine (zStar_change he (hp.positive hg hc) (hq.positive hh hc)).trans ?_
  refine (div_le_div₀ htop hPQ (by positivity)
    (mul_le_mul hp hq (mul_pos hc hd').le (hp.positive hg hc).le)).trans_eq ?_
  field_simp

/-- A combined constant for the small and large perturbation cases. -/
def lineCost (B c : ℝ) := B/c + B*perturbCost B/c^2 + perturbCost B/c

theorem lineCost_pos (hB : 0 < B) (hc : 0 < c) : 0 < lineCost B c := by
  have := perturbCost_pos hB
  unfold lineCost
  positivity

/-- Lines (iii), for every prefix. The two tail divisors are retained
separately and need not be comparable. -/
theorem prepared_change (he : ‖e‖ = 1)
    (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound T g N B) (hb' : ScaledBound U h N B)
    (hp : Pull T g N e c) (hq : Pull U h N e c)
    (hs : ∑ j ∈ range N, ‖T j - U j‖ ≤ ξ) (hk : k ≤ N) :
    ‖prepared T N e k - prepared U N e k‖ ≤
      lineCost B c * ((divisor g k (N-k))⁻¹ + (divisor h k (N-k))⁻¹) * ξ := by
  have hx : 0 ≤ ξ := le_trans (sum_nonneg fun _ _ => norm_nonneg _) hs
  have hc' := perturbCost_pos hB
  have h₁ := divisor_pos hg 0 k
  have h₂ := divisor_pos hg k (N-k)
  have h₃ := divisor_pos hh 0 k
  have h₄ := divisor_pos hh k (N-k)
  by_cases hsmall : ξ ≤ 1
  · have hseg := hb.segment_le hg 0 k (by omega)
    have hΔ := segment_change_small hB.le hh hb' hs hsmall hk
    have hZ := zStar_change_scaled he hg hh hc hp hq
      (segment_change_small hB.le hh hb' hs hsmall le_rfl)
    have hs₁ := ((segment T 0 k).le_opNorm _).trans
      (mul_le_mul hseg hZ (norm_nonneg _) ((norm_nonneg _).trans hseg))
    have hs₂ := ((segment T 0 k - segment U 0 k).le_opNorm _).trans
      (mul_le_mul hΔ (hq.zStar_le hh hc) (norm_nonneg _) ((norm_nonneg _).trans hΔ))
    have ht₁ : B * divisor g 0 k * (perturbCost B * ξ / (c^2 * divisor g 0 N)) =
        B * perturbCost B / c^2 * (divisor g k (N-k))⁻¹ * ξ := by
      rw [divisor_split g hk]
      field_simp
    have ht₂ : perturbCost B * ξ * divisor h 0 k * (c * divisor h 0 N)⁻¹ =
        perturbCost B / c * (divisor h k (N-k))⁻¹ * ξ := by
      rw [divisor_split h hk]
      field_simp
    rw [map_sub, ht₁] at hs₁
    rw [ht₂] at hs₂
    change ‖segment T 0 k (zStar (segment U 0 N) e) - prepared U N e k‖ ≤ _ at hs₂
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hs₁ hs₂).trans ?_)
    rw [mul_add, add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show B * perturbCost B / c^2 ≤ lineCost B c by
          unfold lineCost
          exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))
        (by positivity)) hx)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show perturbCost B / c ≤ lineCost B c by
          unfold lineCost
          exact le_add_of_nonneg_left (by positivity))
        (by positivity)) hx)
  · have hcost : B/c ≤ lineCost B c := by
      unfold lineCost
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    refine (norm_sub_le _ _).trans ((add_le_add (prepared_bound hg hc hb hp hk)
      (prepared_bound hh hc hb' hq hk)).trans ?_)
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_right hcost (by positivity)).trans ?_
    have := lineCost_pos hB hc
    exact le_mul_of_one_le_right (by positivity) (le_of_not_ge hsmall)

end Kirchhoff.Weights.Phase
