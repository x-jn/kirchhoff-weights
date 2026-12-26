module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From waiting times and sparse coefficients to all weighted norms

The frequency cap `A` in the weight comparison must also bound the actual
frequencies.  Absorbing two extra powers gives a comparison on the original
integer lattice.  There is no reindexing of a series and no regularity
assumption on ratios of successive long waits.
-/

open Filter
open scoped Topology

namespace Damping.Sparse

/-- At generation `j+1`, every real frequency in the allowed range
satisfies the required bound, uniformly in that frequency.
Here `I` denotes the tail from Lemma 3.3, not the dichotomy integral. -/
theorem eventually_absorb {I φ : ℝ → ℝ} {H : ℕ → ℝ} {R a A μ Θ p : ℝ}
    (hR : 0 < R) (ha : 1 < a) (hA : 0 < A) (hμ : 0 < μ)
    (hΘ : 0 < Θ) (hp : 0 < p)
    (hI : Tendsto I atTop (𝓝 0))
    (hH : ∀ j : ℕ, Real.log (R * a ^ j) ^ 2 ≤ H j)
    (hφ : ∀ l : ℕ, 1 ≤ l → ∀ n : ℝ, 1 ≤ n → n ≤ A * (R * a ^ l) →
      φ n ≤ Real.sqrt (I (R * a ^ l)) * H (l - 1)) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℝ, 1 ≤ n → n ≤ A * (R * a ^ (j + 1)) →
      Θ * φ n + p * Real.log n ≤ μ * H j := by
  have ha₀ : 0 < a := lt_trans zero_lt_one ha
  have hfreq : Tendsto (fun j : ℕ => R * a ^ j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop hR
  have hnext : Tendsto (fun j : ℕ => R * a ^ (j + 1)) atTop atTop := by
    simpa only [pow_succ', mul_assoc] using
      (tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop (mul_pos hR ha₀)
  have ht : Tendsto (fun j : ℕ => Θ * Real.sqrt (I (R * a ^ (j + 1))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      (hI.comp hnext).sqrt.const_mul Θ
  have hlog : Tendsto (fun j : ℕ => Real.log (R * a ^ j)) atTop atTop :=
    Real.tendsto_log_atTop.comp hfreq
  filter_upwards [ht.eventually_lt_const (half_pos hμ),
      hlog.eventually (eventually_ge_atTop (Real.log (A * a))),
      hlog.eventually (eventually_ge_atTop (4 * p / μ))] with j htj hcap hlarge
  intro n hn hupper
  let L := Real.log (R * a ^ j)
  have hL : 0 ≤ L := le_trans (by positivity : 0 ≤ 4 * p / μ) hlarge
  have hlinear : 4 * p ≤ L * μ := (div_le_iff₀ hμ).mp hlarge
  have hlogn : Real.log n ≤ 2 * L := by
    calc
      Real.log n ≤ Real.log (A * (R * a ^ (j + 1))) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one hn) hupper
      _ = Real.log (A * a) + L := by
        rw [show A * (R * a ^ (j + 1)) = (A * a) * (R * a ^ j) by rw [pow_succ]; ring,
          Real.log_mul (by positivity) (by positivity)]
      _ ≤ 2 * L := by change Real.log (A * a) ≤ L at hcap; linarith
  have hL2 : L ^ 2 ≤ H j := hH j
  have hHj : 0 ≤ H j := (sq_nonneg _).trans hL2
  have htail : φ n ≤ Real.sqrt (I (R * a ^ (j + 1))) * H j :=
    hφ (j + 1) (Nat.succ_pos j) n hn hupper
  have hw : Θ * φ n ≤ μ / 2 * H j := by
    calc
      _ ≤ Θ * (Real.sqrt (I (R * a ^ (j + 1))) * H j) :=
        mul_le_mul_of_nonneg_left htail hΘ.le
      _ ≤ μ / 2 * H j := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right htj.le hHj
  have hpoly : p * Real.log n ≤ μ / 2 * H j := by
    calc
      _ ≤ p * (2 * L) := mul_le_mul_of_nonneg_left hlogn hp.le
      _ ≤ μ / 2 * L ^ 2 := by linarith only [mul_le_mul_of_nonneg_right hlinear hL]
      _ ≤ μ / 2 * H j := mul_le_mul_of_nonneg_left hL2 (half_pos hμ).le
  linarith only [hw, hpoly]

/-- Scalar comparison, allowing any real power `q`. -/
theorem weighted_pair_le {n θ q M C u v : ℝ} (hn : 0 < n)
    (habsorb : θ + (q + 2) * Real.log n ≤ M) (hM : 0 ≤ M)
    (hcoeff : |u| + |v| ≤ C * Real.exp (-M)) :
    Real.exp θ * n ^ q * (u ^ 2 + v ^ 2) ≤ C ^ 2 * (n ^ 2)⁻¹ := by
  have hs : u ^ 2 + v ^ 2 ≤ (C * Real.exp (-M)) ^ 2 := by
    calc
      _ ≤ (|u| + |v|) ^ 2 := by
        nlinarith only [sq_abs u, sq_abs v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hcoeff 2
  calc
    _ ≤ Real.exp θ * n ^ q * (C * Real.exp (-M)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = C ^ 2 * Real.exp (θ + Real.log n * q + 2 * (-M)) := by
      rw [Real.rpow_def_of_pos hn q, Real.exp_add, Real.exp_add, two_mul, Real.exp_add]
      ring
    _ ≤ C ^ 2 * Real.exp (-(2 * Real.log n)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [habsorb, hM])) (sq_nonneg _)
    _ = _ := by rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn, pow_two n]

/-- Proposition 3.2's coefficient estimate and Lemma 3.3's weight bound
imply (eq:data) for the same input sequences. `F` is the exceptional label
in generation one. The generation-zero labels are unrestricted as well.
No information about the zeroth Fourier coefficient is needed. -/
theorem summable {D : Type*} (F : D) {ω : ℕ → D → ℕ}
    {I φ : ℝ → ℝ} {H u₀ u₁ : ℕ → ℝ} {R a A μ C : ℝ}
    (hR : 0 < R) (ha : 1 < a) (hA : 0 < A) (hμ : 0 < μ)
    (hI : Tendsto I atTop (𝓝 0))
    (hH : ∀ j : ℕ, Real.log (R * a ^ j) ^ 2 ≤ H j)
    (hφ : ∀ l : ℕ, 1 ≤ l → ∀ n : ℝ, 1 ≤ n → n ≤ A * (R * a ^ l) →
      φ n ≤ Real.sqrt (I (R * a ^ l)) * H (l - 1))
    (hω : ∀ l d, (ω l d : ℝ) ≤ A * (R * a ^ l))
    (hoff : ∀ n : ℕ, 1 ≤ n → ¬ (∃ l d, n = ω l d) → u₀ n = 0 ∧ u₁ n = 0)
    (hcoeff : ∀ l d, 1 ≤ l → (l,d) ≠ (1,F) →
      |u₀ (ω l d)| + |u₁ (ω l d)| ≤ C * Real.exp (-μ * H (l - 1))) :
    ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      Summable (fun n : ℕ => Real.exp (Θ * φ n) * (n : ℝ) ^ q *
        (u₀ n ^ 2 + u₁ n ^ 2)) := by
  intro Θ hΘ q hq
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (eventually_absorb hR ha hA hμ hΘ (by positivity : 0 < q + 2) hI hH hφ)
  refine Summable.of_norm_bounded_eventually_nat
    (((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_left (C ^ 2)) ?_
  have hcut : ∀ᶠ n : ℕ in atTop, A * (R * a ^ (L + 1)) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hcut, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hs : ∃ l d, n = ω l d
  · obtain ⟨l, d, rfl⟩ := hs
    have hl : L + 1 < l := by
      by_contra! h
      exact hn.not_ge ((hω l d).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le h) hR.le) hA.le))
    have hne : (l,d) ≠ (1,F) := by
      intro he
      have he' : l = 1 := congrArg Prod.fst he
      omega
    have hn' : (1 : ℝ) ≤ (ω l d : ℝ) := by exact_mod_cast hn₁
    have hw := hL (l - 1) (by omega) (ω l d) hn'
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at hw
    have hH' : 0 ≤ H (l - 1) := (sq_nonneg _).trans (hH _)
    apply weighted_pair_le (zero_lt_one.trans_le hn') (hw (hω l d)) (mul_nonneg hμ.le hH')
    rw [← neg_mul]
    exact hcoeff l d (by omega) hne
  · obtain ⟨hu, hv⟩ := hoff n hn₁ hs
    simp only [hu, hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero]
    positivity

/-- Equation (eq:data) supplies the initial weighted moment from (eq:classa)
at every positive radius, by taking the powers 3 and 1. -/
theorem classa_of_data {φ : ℝ → ℝ} {u₀ u₁ : ℕ → ℝ}
    (hdata : ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      Summable (fun n : ℕ => Real.exp (Θ * φ n) * (n : ℝ) ^ q *
        (u₀ n ^ 2 + u₁ n ^ 2))) (r : ℝ) (hr : 0 < r) :
    Summable (fun n : ℕ => (n : ℝ) * Real.exp (r * φ n) *
      ((n : ℝ) ^ 2 * u₀ n ^ 2 + u₁ n ^ 2)) := by
  have h₃ := hdata r hr (↑(3 : ℕ)) (by positivity)
  have h₁ := hdata r hr (↑(1 : ℕ)) (by positivity)
  refine Summable.of_norm_bounded_eventually_nat (h₃.add h₁) ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_natCast, Real.rpow_natCast, pow_one]
  linarith only [show 0 ≤ Real.exp (r * φ n) * (n : ℝ) ^ 3 * u₁ n ^ 2 by positivity,
    show 0 ≤ Real.exp (r * φ n) * (n : ℝ) * u₀ n ^ 2 by positivity]

/-- Both spectral coefficients are in the domain of every nonnegative
power of the Dirichlet Laplacian. The eigenvalues of the Laplacian are
`n^2`, hence the exponent `4 * b` in the squared norm. -/
theorem smooth_of_data {φ : ℝ → ℝ} {u₀ u₁ : ℕ → ℝ}
    (hφ : ∀ x : ℝ, 1 ≤ x → 0 ≤ φ x)
    (hdata : ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      Summable (fun n : ℕ => Real.exp (Θ * φ n) * (n : ℝ) ^ q *
        (u₀ n ^ 2 + u₁ n ^ 2))) (b : ℝ) (hb : 0 ≤ b) :
    Summable (fun n : ℕ => (n : ℝ) ^ (4 * b) * u₀ n ^ 2) ∧
    Summable (fun n : ℕ => (n : ℝ) ^ (4 * b) * u₁ n ^ 2) := by
  have hall (u : ℕ → ℝ) (hu : ∀ n, u n ^ 2 ≤ u₀ n ^ 2 + u₁ n ^ 2) :
      Summable (fun n : ℕ => (n : ℝ) ^ (4 * b) * u n ^ 2) := by
    refine Summable.of_norm_bounded_eventually_nat
      (hdata 1 zero_lt_one (4 * b + 1) (by positivity)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have he : 1 ≤ Real.exp (1 * φ n) :=
      Real.one_le_exp_iff.mpr (by rw [one_mul]; exact hφ n hn')
    have hw : (n : ℝ) ^ (4 * b) ≤ Real.exp (1 * φ n) * (n : ℝ) ^ (4 * b + 1) := by
      calc
        _ ≤ (n : ℝ) ^ (4 * b + 1) :=
          Real.rpow_le_rpow_of_exponent_le hn' (le_add_of_nonneg_right zero_le_one)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) he
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul hw (hu n) (sq_nonneg _) (by positivity)
  exact ⟨hall u₀ (fun _ => le_add_of_nonneg_right (sq_nonneg _)),
    hall u₁ (fun _ => le_add_of_nonneg_left (sq_nonneg _))⟩

end Damping.Sparse
