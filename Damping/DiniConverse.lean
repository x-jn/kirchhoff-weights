module

public import Damping.Dini
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A reverse dyadic comparison

The lower block estimate recovers discrete summability from an actual
finite integral. Together the estimates characterize the integral criterion
by the dyadic differences used in the Osgood argument.
-/

open Set MeasureTheory

namespace Damping.Dini

/-- A lower block estimate on the full half-line. -/
theorem summable_dyadic_of_integrableOn {F : ℝ → ℝ}
    (hF : MonotoneOn F (Ici 1)) (h0 : ∀ x ≥ 1, 0 ≤ F x)
    (hI : IntegrableOn (fun x => F x / x ^ 2) (Ioi 1)) :
    Summable (fun j : ℕ => F (2 ^ j) / 2 ^ j) := by
  have hp : Monotone (fun j : ℕ => (2 : ℝ) ^ j) :=
    fun _ _ hj => pow_le_pow_right₀ one_le_two hj
  rw [← iUnion_dyadic] at hI
  have hs := (hasSum_integral_iUnion (fun _ => measurableSet_Ioc)
    hp.pairwise_disjoint_on_Ioc_succ hI).summable
  change Summable (fun j : ℕ => ∫ x in Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1)), F x / x ^ 2) at hs
  have hpow (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (h0 _ (hpow j)) (by positivity))
    (fun j => ?_) (hs.mul_left 4)
  have hblock : IntegrableOn (fun x => F x / x ^ 2)
      (Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1))) :=
    hI.mono_set (subset_iUnion (fun i : ℕ => Ioc ((2 : ℝ) ^ i) (2 ^ (i + 1))) j)
  have hfin : volume (Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1))) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hpj : 0 < (2 : ℝ) ^ j := by positivity
  have hlow : ∀ x ∈ Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1)),
      F (2 ^ j) / (2 ^ (j + 1)) ^ 2 ≤ F x / x ^ 2 := by
    intro x hx
    have hx1 := (hpow j).trans hx.1.le
    have hx0 := hpj.trans hx.1
    exact div_le_div₀ (h0 _ hx1) (hF (hpow j) hx1 hx.1.le) (sq_pos_of_pos hx0)
      ((sq_le_sq₀ hx0.le (by positivity)).2 hx.2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_ge_of_const_le_real measurableSet_Ioc hfin hlow hblock)
    (by norm_num : (0 : ℝ) ≤ 4))
  rw [Real.volume_real_Ioc_of_le (show (2 : ℝ) ^ j ≤ 2 ^ (j+1) from hp (Nat.le_succ j)), pow_succ]
  field_simp
  exact le_of_eq (by ring)

theorem integrableOn_iff_summable_dyadic {F : ℝ → ℝ}
    (hF : MonotoneOn F (Ici 1)) (h0 : ∀ x ≥ 1, 0 ≤ F x) :
    IntegrableOn (fun x => F x / x ^ 2) (Ioi 1) ↔
      Summable (fun j : ℕ => F (2 ^ j) / 2 ^ j) :=
  ⟨summable_dyadic_of_integrableOn hF h0, integrableOn_of_summable_dyadic hF h0⟩

/-- A finite integral controls the upper grid values, hence also the
right-endpoint increments. No growth condition on the damping is needed
in this direction. -/
theorem summable_increments_of_integrableOn {γ W : ℝ → ℝ}
    (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hW : MonotoneOn W (Ici 1)) (hW0 : ∀ x ≥ 1, 0 ≤ W x)
    (hI : IntegrableOn (fun x => (1 + γ x) * W x / x ^ 2) (Ioi 1)) :
    Summable (fun j : ℕ =>
      (W (2 ^ (j + 1)) - W (2 ^ j)) / (2 ^ (j + 1) / (1 + γ (2 ^ (j + 1))))) := by
  have h1 (x : ℝ) (hx : 1 ≤ x) := add_nonneg zero_le_one (hγ0 x hx)
  have hF : MonotoneOn (fun x => (1 + γ x) * W x) (Ici 1) := by
    intro x hx y hy hxy
    exact mul_le_mul (add_le_add_right (hγ hx hy hxy) _) (hW hx hy hxy)
      (hW0 _ hx) (h1 _ hy)
  have hs := (summable_nat_add_iff 1).2 (summable_dyadic_of_integrableOn hF
    (fun x hx => mul_nonneg (h1 x hx) (hW0 x hx)) hI)
  have hpow (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  refine Summable.of_nonneg_of_le (fun j =>
    div_nonneg (sub_nonneg.2 (hW (hpow j) (hpow (j+1))
      (pow_le_pow_right₀ one_le_two (Nat.le_succ j)))) (cutoff_pos hγ0 _ (hpow (j+1))).le)
    (fun j => ?_) hs
  rw [div_div_eq_mul_div, mul_comm (1 + γ (2 ^ (j + 1)))]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ (hW0 _ (hpow j))) (h1 _ (hpow (j+1))))
    (by positivity)

/-- Exact dyadic criterion for a positive radius. -/
theorem integrableOn_iff_summable_increments {γ φ : ℝ → ℝ} {θ r : ℝ}
    (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hr : 0 < r) :
    IntegrableOn (fun x => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1) ↔
    Summable (fun j : ℕ =>
      ((r * φ (2 ^ (j + 1)) + γ (2 ^ (j + 1))) - (r * φ (2 ^ j) + γ (2 ^ j))) /
        (2 ^ (j + 1) / (1 + γ (2 ^ (j + 1))))) := by
  constructor
  · intro hI
    have h1 (x : ℝ) (hx : 1 ≤ x) := add_nonneg zero_le_one (hγ0 x hx)
    have h2 (x : ℝ) (hx : 1 ≤ x) := add_nonneg (hφ0 x hx) (hγ0 x hx)
    have h3 (x : ℝ) (hx : 1 ≤ x) := add_nonneg (mul_nonneg hr.le (hφ0 x hx)) (hγ0 x hx)
    have hW : MonotoneOn (fun x => r * φ x + γ x) (Ici 1) := by
      intro x hx y hy hxy
      exact add_le_add (mul_le_mul_of_nonneg_left (hφ hx hy hxy) hr.le) (hγ hx hy hxy)
    apply summable_increments_of_integrableOn hγ hγ0 hW h3
    have hF : MonotoneOn (fun x => (1 + γ x) * (φ x + γ x)) (Ici 1) := by
      intro x hx y hy hxy
      exact mul_le_mul (add_le_add_right (hγ hx hy hxy) _)
        (add_le_add (hφ hx hy hxy) (hγ hx hy hxy)) (h2 _ hx) (h1 _ hy)
    have hG : MonotoneOn (fun x => (1 + γ x) * (r * φ x + γ x)) (Ici 1) := by
      intro x hx y hy hxy
      exact mul_le_mul (add_le_add_right (hγ hx hy hxy) _) (hW hx hy hxy) (h3 _ hx) (h1 _ hy)
    have hs := summable_dyadic_of_integrableOn hF (fun x hx => mul_nonneg (h1 x hx) (h2 x hx)) hI
    apply integrableOn_of_summable_dyadic hG (fun x hx => mul_nonneg (h1 x hx) (h3 x hx))
    have hpow (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    refine Summable.of_nonneg_of_le (fun j =>
      div_nonneg (mul_nonneg (h1 _ (hpow j)) (h3 _ (hpow j))) (by positivity))
      (fun j => ?_) (hs.mul_left (r + 1))
    rw [← mul_div_assoc, mul_left_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (h1 _ (hpow j))
    linarith only [hφ0 _ (hpow j), mul_nonneg hr.le (hγ0 _ (hpow j))]
  · exact fun hs => Classical.byContradiction fun h => not_summable_dyadic hγ hγ0 hθ hquot hφ hφ0 h hr hs

end Damping.Dini
