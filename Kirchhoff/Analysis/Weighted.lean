module

public import Kirchhoff.Analysis.Limit

@[expose] public section

/-! # Convergence in weighted energy on compact time intervals

The summable majorant is required only for all sufficiently large truncations.
The square sums for the errors are themselves proved summable on this tail.
Applying dominated convergence to the product of the index filter and the
principal filter of the time interval makes the convergence uniform in time.
-/

noncomputable section

namespace Kirchhoff.Analysis.Limit

open Set Filter
open scoped Topology

variable {T τ : ℝ} {X V : ℕ → ℝ → ℕ → ℝ} {x v : ℝ → ℕ → ℝ}

private theorem zero_uniform_iff {F : ℕ → ℝ → ℝ} {s : Set ℝ} :
    TendstoUniformlyOn F (fun _ => 0) atTop s ↔
      Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ 𝓟 s) (𝓝 0) := by
  rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero ℝ, tendsto_comap_iff]
  simp [Function.comp_def]

/-- Uniform Tannery test with an eventual majorant. -/
theorem uniformly_zero_tsum {s : Set ℝ} {F : ℕ → ℝ → ℕ → ℝ} {M : ℕ → ℝ}
    (hM : Summable M) (hb : ∀ᶠ N in atTop, ∀ t ∈ s, ∀ n, ‖F N t n‖ ≤ M n)
    (hl : ∀ n, TendstoUniformlyOn (fun N t => F N t n) (fun _ => 0) atTop s) :
    (∀ᶠ N in atTop, ∀ t ∈ s, Summable (F N t)) ∧
    TendstoUniformlyOn (fun N t => ∑' n, F N t n) (fun _ => 0) atTop s := by
  refine ⟨hb.mono fun N hN t ht => .of_norm_bounded hM (hN t ht), ?_⟩
  rw [zero_uniform_iff]
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun p : ℕ × ℝ => F p.1 p.2) (g := fun _ => (0 : ℝ)) hM
    (fun n => zero_uniform_iff.mp (hl n)) (eventually_prod_principal_iff.mpr hb)
  simpa only [tsum_zero] using h

theorem Converges.error_majorant (hx : Converges T X x) (hX : Majorant T X) :
    Majorant T (fun N t n => X N t n - x t n) := by
  intro τ hτ k
  obtain ⟨M, hM, hm⟩ := hX τ hτ k
  obtain ⟨m, hm', hb⟩ := hx.rapidOn hX τ hτ k
  refine ⟨_, hM.add hm', ?_⟩
  filter_upwards [hm] with N hN t ht n
  have hfreq : 0 ≤ freq n := by unfold freq; positivity
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg hfreq k)).trans
    ((mul_add _ _ _).le.trans (add_le_add (hN t ht n) (hb t ht n)))

private theorem Converges.error_tendsto (hx : Converges T X x) (hτ : τ ∈ Ico 0 T) (n : ℕ) :
    Tendsto (fun p : ℕ × ℝ => X p.1 p.2 n - x p.2 n)
      (atTop ×ˢ 𝓟 (Icc 0 τ)) (𝓝 0) := by
  have h := hx τ hτ n
  rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero ℝ, tendsto_comap_iff] at h
  exact h

/-- Absolute convergence of every weighted difference, uniformly on the time interval. -/
theorem Converges.weighted_abs (hx : Converges T X x) (hX : Majorant T X)
    (hτ : τ ∈ Ico 0 T) (k : ℕ) :
    (∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ,
      Summable (fun n => freq n ^ k * |X N t n - x t n|)) ∧
    TendstoUniformlyOn (fun N t => ∑' n, freq n ^ k * |X N t n - x t n|)
      (fun _ => 0) atTop (Icc 0 τ) := by
  obtain ⟨M, hM, hm⟩ := hx.error_majorant hX τ hτ k
  apply uniformly_zero_tsum (F := fun N t n => freq n ^ k * |X N t n - x t n|) hM
  · filter_upwards [hm] with N hN t ht n
    rw [Real.norm_of_nonneg (by unfold freq; positivity)]
    exact hN t ht n
  intro n
  rw [zero_uniform_iff]
  simpa only [abs_zero, mul_zero] using (hx.error_tendsto hτ n).abs.const_mul (freq n ^ k)

/-- Uniform convergence of one coordinate family in any polynomially weighted
squared energy distance. -/
theorem Converges.weighted_sq (hx : Converges T X x) (hX : Majorant T X)
    (hτ : τ ∈ Ico 0 T) (k : ℕ) :
    (∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ,
      Summable (fun n => freq n ^ (2 * k) * (X N t n - x t n) ^ 2)) ∧
    TendstoUniformlyOn (fun N t => ∑' n, freq n ^ (2 * k) * (X N t n - x t n) ^ 2)
      (fun _ => 0) atTop (Icc 0 τ) := by
  obtain ⟨M, hM, hm⟩ := hx.error_majorant hX τ hτ k
  apply uniformly_zero_tsum (F := fun N t n => freq n ^ (2 * k) * (X N t n - x t n) ^ 2)
    (Kirchhoff.Analysis.Limit.summable_sq hM)
  · filter_upwards [hm] with N hN t ht n
    have hf : 0 ≤ freq n := by unfold freq; positivity
    rw [Real.norm_of_nonneg (by positivity), Nat.mul_comm, pow_mul]
    have hu := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hf k) (abs_nonneg _)) (hN t ht n) 2
    simpa only [mul_pow, sq_abs] using hu
  intro n
  rw [zero_uniform_iff]
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
    ((hx.error_tendsto hτ n).pow 2).const_mul (freq n ^ (2 * k))


/-- Both components converge together for every nonnegative weight of at most
polynomial growth. Neither the subsequence nor the time interval is changed. -/
theorem Converges.weighted_pair
    (hx : Converges T X x) (hv : Converges T V v) (hX : Majorant T X) (hV : Majorant T V)
    (hτ : τ ∈ Ico 0 T) {w : ℕ → ℝ} {k : ℕ} {C : ℝ}
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ C * freq n ^ (2 * k)) :
    (∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ,
      Summable (fun n => w n * ((X N t n - x t n) ^ 2 + (V N t n - v t n) ^ 2))) ∧
    TendstoUniformlyOn
      (fun N t => ∑' n, w n * ((X N t n - x t n) ^ 2 + (V N t n - v t n) ^ 2))
      (fun _ => 0) atTop (Icc 0 τ) := by
  obtain ⟨hxs, hxl⟩ := hx.weighted_sq hX hτ k
  obtain ⟨hvs, hvl⟩ := hv.weighted_sq hV hτ k
  let E (N : ℕ) (t : ℝ) (n : ℕ) :=
    w n * ((X N t n - x t n) ^ 2 + (V N t n - v t n) ^ 2)
  let Y (N : ℕ) (t : ℝ) (n : ℕ) := freq n ^ (2 * k) * (X N t n - x t n) ^ 2
  let Z (N : ℕ) (t : ℝ) (n : ℕ) := freq n ^ (2 * k) * (V N t n - v t n) ^ 2
  have he (N : ℕ) (t : ℝ) (n : ℕ) : 0 ≤ E N t n :=
    mul_nonneg (hw n).1 (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hu (N : ℕ) (t : ℝ) (n : ℕ) : E N t n ≤ C * (Y N t n + Z N t n) := by
    unfold E Y Z
    rw [← mul_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw n).2 (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hs : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ, Summable (E N t) := by
    filter_upwards [hxs, hvs] with N hN hN' t ht
    exact .of_nonneg_of_le (he N t) (hu N t) (((hN t ht).add (hN' t ht)).mul_left C)
  refine ⟨hs, ?_⟩
  rw [zero_uniform_iff] at hxl hvl ⊢
  have hup := (hxl.add hvl).const_mul C
  rw [add_zero, mul_zero] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact Eventually.of_forall fun p => tsum_nonneg (he p.1 p.2)
  rw [eventually_prod_principal_iff]
  filter_upwards [hs, hxs, hvs] with N hN hN' hN'' t ht
  have hY : Summable (Y N t) := hN' t ht
  have hZ : Summable (Z N t) := hN'' t ht
  have h := (hN t ht).tsum_le_tsum (hu N t) ((hY.add hZ).mul_left C)
  rw [tsum_mul_left, hY.tsum_add hZ] at h
  exact h

/-- Real spectral powers, in particular the weights with exponent `4 * σ`. -/
theorem Converges.weighted_pair_real
    (hx : Converges T X x) (hv : Converges T V v) (hX : Majorant T X) (hV : Majorant T V)
    (hτ : τ ∈ Ico 0 T) (s : ℝ) :
    (∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ,
      Summable (fun n => freq n ^ s * ((X N t n - x t n) ^ 2 + (V N t n - v t n) ^ 2))) ∧
    TendstoUniformlyOn
      (fun N t => ∑' n, freq n ^ s * ((X N t n - x t n) ^ 2 + (V N t n - v t n) ^ 2))
      (fun _ => 0) atTop (Icc 0 τ) := by
  obtain ⟨k, hk⟩ := exists_nat_ge s
  apply hx.weighted_pair hv hX hV hτ (k := k) (C := 1)
  intro n
  have hf : 1 ≤ freq n := by simp [freq]
  refine ⟨Real.rpow_nonneg (zero_le_one.trans hf) _, ?_⟩
  rw [one_mul, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hf (hk.trans (by simp; linarith))

end Kirchhoff.Analysis.Limit
