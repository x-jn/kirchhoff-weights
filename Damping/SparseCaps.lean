module

public import Damping.SparseWaits

@[expose] public section

/-!
# Endpoint comparisons for spectral packets

An entire cluster is bounded by the weight at the upper endpoint of its
allowed frequency range. No growth bound on adjacent values of the weight
is needed.
-/

open Damping.Waits
open Filter MeasureTheory Set

namespace Damping.Sparse

/-- Fix the cap and the offset before selecting the actual frequencies.
The margin permits both nearest-integer rounding and whole packets of
radius at most one around spectral points with bounded location error.
Taking `j = l` gives the cap for a label, while `l ≤ j + 1` covers every
label active in generation `j`. -/
theorem common_frequency_cap {a P : ℝ} (ha : 1 < a) (hP : 0 ≤ P) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ k : ℕ, 1 ≤ k ∧ A ≤ a ^ (k - 1) ∧
      ∀ (C₀ R : ℝ), 1 ≤ R → C₀ + 1 ≤ R →
      ∀ j l : ℕ, l ≤ j + 1 → ∀ Ω ω : ℝ, Ω ≤ a ^ l * P →
        |ω - R * Ω| ≤ C₀ + 1 → ω ≤ A * freq R a j := by
  let A := 1 + a * P
  have ha₀ := zero_le_one.trans ha.le
  obtain ⟨k, hk, hshift⟩ := exists_shift ha A
  refine ⟨A, le_add_of_nonneg_right (mul_nonneg ha₀ hP), k, hk, hshift, ?_⟩
  intro C₀ R hR hC j l hl Ω ω hΩ hω
  have hR₀ := zero_le_one.trans hR
  have h₁ := (le_abs_self _).trans hω
  have h₂ : R * Ω ≤ R * (a ^ (j + 1) * P) :=
    mul_le_mul_of_nonneg_left (hΩ.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha.le hl) hP)) hR₀
  calc
    ω ≤ R * (a ^ (j + 1) * P) + freq R a j := by
      linarith only [h₁, h₂, hC, le_freq hR₀ ha.le j]
    _ = A * freq R a j := by rw [freq, pow_succ]; unfold A; ring


/-- Summability on the real upper endpoints of a geometric family of
frequency intervals. The first two generations may be arbitrary. -/
theorem endpoint_summable {γ φ : ℝ → ℝ} {x v : ℕ → ℝ} {R a A μ C Θ q : ℝ} {k : ℕ}
    (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ r ≥ 0, 0 ≤ γ r)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ r ≥ 1, 0 ≤ φ r)
    (hfin : IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1))
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k - 1))
    (hcoeff : ∀ l, 2 ≤ l → |x l| + |v l| ≤
      C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (l - 1)))
    (hΘ : 0 < Θ) (hq : 0 < q) :
    Summable (fun l : ℕ => Real.exp (Θ * φ (A * freq R a l)) *
      (A * freq R a l) ^ q * (x l ^ 2 + v l ^ 2)) := by
  have hi := density_integrable hγ hγ0 hφ hφ0 hfin
  have hH := long_ge_log_sq (k := k) hγ0 hφ0 hR ha hA
  have hw := weight_le_long hγ0 hφ hφ0 (tail_antitone hγ0 hφ0 hi)
    (tail_pos hγ0 hφ0 hi) ha hA hk hshift hR
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (eventually_absorb (zero_lt_one.trans_le hR) ha (zero_lt_one.trans_le hA)
      hμ hΘ (by positivity : 0 < q + 2) (tail_tendsto_zero hi) hH hw)
  have hs := summable_geometric_of_lt_one (by positivity : 0 ≤ (a ^ 2)⁻¹)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha (by decide : 2 ≠ 0)))
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_left (C ^ 2 * ((A * R) ^ 2)⁻¹)) ?_
  filter_upwards [eventually_ge_atTop (L + 2)] with l hl
  have hc := one_le_mul_of_one_le_of_one_le hA (one_le_freq hR ha.le l)
  have hc₀ := zero_lt_one.trans_le hc
  have hu := hL (l - 1) (by omega) (A * freq R a l) hc
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at hu
  have hpos := (sq_nonneg _).trans (hH (l - 1))
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ C ^ 2 * ((A * freq R a l) ^ 2)⁻¹ := by
      apply weighted_pair_le hc₀ (hu le_rfl) (mul_nonneg hμ.le hpos)
      rw [← neg_mul]
      exact hcoeff l (by omega)
    _ = _ := by
      rw [freq, ← mul_assoc A R, mul_pow, mul_inv, inv_pow, pow_right_comm a l 2, mul_assoc]

/-- Undoing the `β` scaling of the displacement and velocity in a cluster
with frequencies at least one. -/
theorem scaled_initial_pair_le {β ω : ℝ} (hβ : 0 < β) (hω : 1 ≤ ω) (x v : ℝ) :
    (x / (Real.sqrt β * ω)) ^ 2 + (v / β) ^ 2 ≤
      (β⁻¹ + (β ^ 2)⁻¹) * (x ^ 2 + v ^ 2) := by
  have hb : β ≤ β * ω ^ 2 := le_mul_of_one_le_right hβ.le (one_le_pow₀ hω)
  have hx : (x / (Real.sqrt β * ω)) ^ 2 ≤ β⁻¹ * x ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hβ.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hβ.trans_le hb) hβ).mpr hb) (sq_nonneg _)
  rw [div_pow v, div_eq_inv_mul (v ^ 2)]
  linarith only [hx, show 0 ≤ β⁻¹ * v ^ 2 by positivity,
    show 0 ≤ (β ^ 2)⁻¹ * x ^ 2 by positivity]

/-- A nondecreasing weight may jump anywhere inside the cluster. The
pointwise bound uses its value at the inclusive upper endpoint `b`. -/
theorem weighted_cluster_le {φ : ℝ → ℝ} {β ω Θ q b : ℝ}
    (hφ : MonotoneOn φ (Ici 1)) (hβ : 0 < β) (hω : 1 ≤ ω) (hb : ω ≤ b)
    (hΘ : 0 < Θ) (hq : 0 < q) (x v : ℝ) :
    Real.exp (Θ * φ ω) * ω ^ q * ((x / (Real.sqrt β * ω)) ^ 2 + (v / β) ^ 2) ≤
      (β⁻¹ + (β ^ 2)⁻¹) * (Real.exp (Θ * φ b) * b ^ q * (x ^ 2 + v ^ 2)) := by
  have hω₀ := zero_le_one.trans hω
  have hw : Real.exp (Θ * φ ω) * ω ^ q ≤ Real.exp (Θ * φ b) * b ^ q :=
    mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (hφ hω (hω.trans hb) hb) hΘ.le)) (Real.rpow_le_rpow hω₀ hb hq.le)
      (Real.rpow_nonneg hω₀ _) (Real.exp_nonneg _)
  have hb₀ := hω₀.trans hb
  calc
    _ ≤ Real.exp (Θ * φ b) * b ^ q * ((β⁻¹ + (β ^ 2)⁻¹) * (x ^ 2 + v ^ 2)) :=
      mul_le_mul hw (scaled_initial_pair_le hβ hω x v) (by positivity) (by positivity)
    _ = _ := by ring

end Damping.Sparse
