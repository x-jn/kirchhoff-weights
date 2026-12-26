module

public import Damping.DiniBlocks
public import Damping.Osgood
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the damping integral to the Osgood criterion

On the dyadic grid the reciprocal of the cutoff function decreases by a
uniform factor at most `2 ^ θ / 2`. This permits summation by parts on the
grid, including when the given weight is discontinuous. The estimate is
stable under moving the observations one octave to the right.
-/

open Set MeasureTheory

namespace Damping.Dini

variable {γ φ W : ℝ → ℝ} {θ r : ℝ}

section Growth

/-- Strictly sublinear growth of `1 + γ` gives a uniform estimate on
successive dyadic blocks. -/
theorem double_le (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    {x : ℝ} (hx : 1 ≤ x) :
    1 + γ (2 * x) ≤ (2 : ℝ) ^ θ * (1 + γ x) := by
  have h2x : x ≤ 2 * x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hp := Real.rpow_pos_of_pos hx0 θ
  have hm := (div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (hγ0 x hx))
    (add_pos_of_pos_of_nonneg zero_lt_one (hγ0 _ (hx.trans h2x)))).1
    (hquot hx (hx.trans h2x) h2x)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le] at hm
  apply (mul_le_mul_iff_right₀ hp).1
  linarith only [hm]

/-- The maximizer defining the running cutoff can be taken at the right
endpoint, regardless of any flat intervals of `γ`. -/
theorem cutoff_monotone (hγ0 : ∀ x ≥ 1, 0 ≤ γ x) (hθ : θ < 1)
    (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)) :
    MonotoneOn (fun x : ℝ => x / (1 + γ x)) (Ici 1) := by
  have split (x : ℝ) (hx : 1 ≤ x) :
      x / (1 + γ x) = x ^ (1 - θ) * (x ^ θ / (1 + γ x)) := by
    rw [← mul_div_assoc, ← Real.rpow_add (zero_lt_one.trans_le hx), sub_add_cancel,
      Real.rpow_one]
  intro x hx y hy hxy
  dsimp only
  rw [split x hx, split y hy]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  exact mul_le_mul (Real.rpow_le_rpow hx0.le hxy (sub_nonneg.2 hθ.le)) (hquot hx hy hxy)
    (div_nonneg (Real.rpow_nonneg hx0.le _) (add_nonneg zero_le_one (hγ0 _ hx)))
    (Real.rpow_nonneg (hx0.le.trans hxy) _)

theorem cutoff_pos (hγ0 : ∀ x ≥ 1, 0 ≤ γ x) (x : ℝ) (hx : 1 ≤ x) :
    0 < x / (1 + γ x) :=
  div_pos (zero_lt_one.trans_le hx) (add_pos_of_pos_of_nonneg zero_lt_one (hγ0 _ hx))

/-- With the monotone quotient hypothesis the damping is in fact Lipschitz
on the *closed* high-frequency half-line. -/
theorem damping_lipschitz (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)) :
    LipschitzOnWith ⟨1 + γ 1, add_nonneg zero_le_one (hγ0 _ le_rfl)⟩ γ (Ici 1) := by
  have hn := cutoff_monotone hγ0 hθ hquot
  have hp (x : ℝ) (hx : 1 ≤ x) := add_pos_of_pos_of_nonneg zero_lt_one (hγ0 x hx)
  have bound (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ y) :
      γ y - γ x ≤ (1 + γ 1) * (y - x) := by
    have h1 := (div_le_div_iff₀ (hp 1 le_rfl) (hp x hx)).1 (hn (mem_Ici.mpr le_rfl) hx hx)
    have h2 := (div_le_div_iff₀ (hp x hx) (hp y hy)).1 (hn hx hy hxy)
    apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hx)).1
    linarith only [h2, mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hxy)]
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  change dist (γ x) (γ y) ≤ (1 + γ 1) * dist x y
  rcases le_total y x with hxy | hxy
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hγ hy hx hxy)),
      abs_of_nonneg (sub_nonneg.2 hxy)]
    exact bound y x hy hx hxy
  · rw [dist_comm, dist_comm x y, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 (hγ hx hy hxy)), abs_of_nonneg (sub_nonneg.2 hxy)]
    exact bound x y hx hy hxy

theorem damping_continuous (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)) :
    ContinuousOn γ (Ici 1) :=
  (damping_lipschitz hγ hγ0 hθ hquot).continuousOn

/-- A global linear bound, including the zero mode. -/
theorem damping_linear_bound (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)) :
    ∀ x ≥ 0, γ x ≤ (1 + γ 1) * (1 + x) := by
  intro x hx
  have h1 := hγ0 1 zero_le_one
  rcases le_total x 1 with hx1 | hx1
  · nlinarith only [hγ hx (mem_Ici.2 zero_le_one) hx1, hx, mul_nonneg h1 hx]
  · have hn := cutoff_monotone (fun t ht => hγ0 t (zero_le_one.trans ht)) hθ hquot
    have hp (t : ℝ) (ht : 0 ≤ t) := add_pos_of_pos_of_nonneg zero_lt_one (hγ0 t ht)
    have hb := (div_le_div_iff₀ (hp 1 zero_le_one) (hp x hx)).1 (hn (mem_Ici.2 le_rfl) hx1 hx1)
    linarith only [h1, hb]

end Growth

/-- A finite Osgood sum forces summability of the weighted endpoint
values. The summable increment is exactly the right-endpoint Osgood term. -/
theorem summable_endpoints (hγ0 : ∀ x ≥ 1, 0 ≤ γ x) (hθ : θ < 1)
    (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hW : MonotoneOn W (Ici 1)) (hW0 : ∀ x ≥ 1, 0 ≤ W x)
    (hs : Summable (fun j : ℕ =>
      (W (2 ^ (j + 1)) - W (2 ^ j)) / (2 ^ (j + 1) / (1 + γ (2 ^ (j + 1)))))) :
    Summable (fun j : ℕ => W (2 ^ j) / (2 ^ j / (1 + γ (2 ^ j)))) := by
  have hpow (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have hq : (2 : ℝ) ^ θ / 2 < 1 := by
    rw [div_lt_one (by norm_num : (0 : ℝ) < 2)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hθ
  refine summable_of_contraction (fun j =>
    div_nonneg (hW0 _ (hpow j)) (cutoff_pos hγ0 _ (hpow j)).le) (fun j =>
    div_nonneg (sub_nonneg.2 (hW (hpow j) (hpow (j+1))
      (pow_le_pow_right₀ one_le_two (Nat.le_succ j)))) (cutoff_pos hγ0 _ (hpow (j+1))).le)
    hq (fun j => ?_) hs
  have hstep := mul_le_mul_of_nonneg_left (double_le hγ0 hquot (hpow j)) (hW0 _ (hpow j))
  rw [pow_succ', div_div_eq_mul_div, div_div_eq_mul_div, div_div_eq_mul_div]
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  field_simp
  linarith only [hstep]

/-- Dini divergence implies divergence of the dyadic right-endpoint sum,
even for a minorant `W` that needs an octave to catch up. -/
theorem not_summable_dyadic_of_shift (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hI : ¬ IntegrableOn (fun x => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1))
    (hW : MonotoneOn W (Ici 1)) (hW0 : ∀ x ≥ 1, 0 ≤ W x)
    {c : ℝ} (hc : 0 < c) (hshift : ∀ x ≥ 1, c * (φ x + γ x) ≤ W (2 * x)) :
    ¬ Summable (fun j : ℕ =>
      (W (2 ^ (j + 1)) - W (2 ^ j)) / (2 ^ (j + 1) / (1 + γ (2 ^ (j + 1))))) := by
  intro hs
  apply hI
  have h1 (x : ℝ) (hx : 1 ≤ x) := add_nonneg zero_le_one (hγ0 x hx)
  have h2 (x : ℝ) (hx : 1 ≤ x) := add_nonneg (hφ0 x hx) (hγ0 x hx)
  have hF : MonotoneOn (fun x => (1 + γ x) * (φ x + γ x)) (Ici 1) := by
    intro x hx y hy hxy
    exact mul_le_mul (add_le_add_right (hγ hx hy hxy) _)
      (add_le_add (hφ hx hy hxy) (hγ hx hy hxy)) (h2 _ hx) (h1 _ hy)
  apply integrableOn_of_summable_dyadic hF (fun x hx => mul_nonneg (h1 x hx) (h2 x hx))
  have hsum := (summable_nat_add_iff 1).2 (summable_endpoints hγ0 hθ hquot hW hW0 hs)
  have hpow (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  refine Summable.of_nonneg_of_le
    (fun j => div_nonneg (mul_nonneg (h1 _ (hpow j)) (h2 _ (hpow j))) (by positivity))
    (fun j => ?_) (hsum.mul_left (2 / c))
  have hxy : (2 : ℝ) ^ j ≤ 2 * 2 ^ j := by linarith only [hpow j]
  have hy := (hpow j).trans hxy
  have aux := mul_le_mul (add_le_add_right (hγ (hpow j) hy hxy) (1 : ℝ))
    (hshift _ (hpow j)) (mul_nonneg hc.le (h2 _ (hpow j))) (h1 _ hy)
  rw [pow_succ', div_div_eq_mul_div]
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  field_simp
  rw [mul_comm (2 : ℝ) ((2 : ℝ) ^ j)] at aux
  linarith only [aux]

/-- The original weight need not be continuous. Any positive radius `r`
works for the same integral criterion. -/
theorem not_summable_dyadic (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hI : ¬ IntegrableOn (fun x => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1))
    (hr : 0 < r) :
    ¬ Summable (fun j : ℕ =>
      ((r * φ (2 ^ (j + 1)) + γ (2 ^ (j + 1))) - (r * φ (2 ^ j) + γ (2 ^ j))) /
        (2 ^ (j + 1) / (1 + γ (2 ^ (j + 1))))) := by
  refine not_summable_dyadic_of_shift (W := fun x => r * φ x + γ x)
    hγ hγ0 hθ hquot hφ hφ0 hI ?_ ?_ (lt_min hr zero_lt_one) ?_
  · intro x hx y hy hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hφ hx hy hxy) hr.le) (hγ hx hy hxy)
  · exact fun x hx => add_nonneg (mul_nonneg hr.le (hφ0 x hx)) (hγ0 x hx)
  · intro x hx
    have hxy : x ≤ 2 * x := by linarith
    have hy := hx.trans hxy
    rw [mul_add]
    exact add_le_add (mul_le_mul (min_le_left r 1) (hφ hx hy hxy) (hφ0 x hx) hr.le)
      ((mul_le_of_le_one_left (hγ0 x hx) (min_le_right r 1)).trans (hγ hx hy hxy))

/-- Direct application of the finite-partition Osgood hypothesis. -/
theorem diverges (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hI : ¬ IntegrableOn (fun x => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1))
    (hr : 0 < r) :
    Osgood.Diverges (fun x => r * φ x + γ x) (fun x => x / (1 + γ x)) := by
  refine Osgood.diverges_of_dyadic (W := fun x => r * φ x + γ x)
    (n := fun x => x / (1 + γ x)) ?_ (cutoff_pos hγ0)
    (not_summable_dyadic hγ hγ0 hθ hquot hφ hφ0 hI hr)
  intro x hx y hy hxy
  exact add_le_add (mul_le_mul_of_nonneg_left (hφ hx hy hxy) hr.le) (hγ hx hy hxy)

end Damping.Dini
