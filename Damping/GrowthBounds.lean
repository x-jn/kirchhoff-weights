module

public import Damping.Growth
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Short-wait growth and the offset in Lemma 3.3

The tail `I` enters the growth and offset estimates only via positivity
and antitonicity. No ratio bound is imposed on consecutive long waits.
-/

noncomputable section

namespace Damping.Waits

open Filter Set

variable {γ φ I : ℝ → ℝ} {θ R a C : ℝ} {k : ℕ}

/-- The regularity hypothesis allows increasing the exponent to a strictly
positive number below one. This also covers constant friction. -/
theorem positive_exponent (hγ0 : ∀ x ≥ 0, 0 ≤ γ x) (hθ : θ < 1)
    (hregular : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ MonotoneOn (fun x : ℝ => x ^ t / (1 + γ x)) (Ici 1) := by
  let t : ℝ := max θ (1 / 2)
  have ht : θ ≤ t := le_max_left _ _
  refine ⟨t, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _),
    max_lt hθ (by norm_num), ?_⟩
  have iden (x : ℝ) (hx : 1 ≤ x) :
      x ^ t / (1 + γ x) = x ^ (t - θ) * (x ^ θ / (1 + γ x)) := by
    rw [← mul_div_assoc, ← Real.rpow_add (zero_lt_one.trans_le hx), sub_add_cancel]
  intro x hx y hy hxy
  change x ^ t / (1 + γ x) ≤ y ^ t / (1 + γ y)
  rw [iden x hx, iden y hy]
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hy0 : 0 ≤ y := hx0.trans hxy
  exact mul_le_mul (Real.rpow_le_rpow hx0 hxy (sub_nonneg.mpr ht)) (hregular hx hy hxy)
    (div_nonneg (Real.rpow_nonneg hx0 _) (add_nonneg zero_le_one (hγ0 x hx0)))
    (Real.rpow_nonneg hy0 _)

/-- Rearranging the regularity inequality at `x` and `x*a`. -/
theorem regular_step (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hregular : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (ha : 1 ≤ a) {x : ℝ} (hx : 1 ≤ x) :
    1 + γ (x * a) ≤ a ^ θ * (1 + γ x) := by
  have hx0 := zero_lt_one.trans_le hx
  have hstep := le_mul_of_one_le_right hx0.le ha
  have hs : x ^ θ / (1 + γ x) ≤ (x * a) ^ θ / (1 + γ (x * a)) :=
    hregular hx (hx.trans hstep) hstep
  have hd := (div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (hγ0 x hx0.le))
    (add_pos_of_pos_of_nonneg zero_lt_one (hγ0 _ (hx0.le.trans hstep)))).mp hs
  rw [Real.mul_rpow hx0.le (zero_le_one.trans ha), mul_assoc] at hd
  exact le_of_mul_le_mul_left hd (Real.rpow_pos_of_pos hx0 _)

/-- An explicit lower bound on `R` ensures the logarithmic part has
ratio at most `a ^ θ`, simultaneously for every generation. -/
theorem log_sq_growth (ha : 1 < a) (hθ : 0 < θ) :
    ∀ᶠ R : ℝ in atTop, ∀ x ≥ R, Real.log (x * a) ^ 2 ≤ a ^ θ * Real.log x ^ 2 := by
  let q := a ^ (θ / 2)
  have ha0 := zero_lt_one.trans ha
  have hq : 1 < q := Real.one_lt_rpow ha (half_pos hθ)
  have hq2 : q ^ 2 = a ^ θ := by
    unfold q
    rw [sq, ← Real.rpow_add ha0, add_halves]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (Real.exp (Real.log a / (q - 1)))] with R hR hbound
  intro x hx
  have hx1 : 1 ≤ x := hR.trans hx
  have hx0 := zero_lt_one.trans_le hx1
  have hlog := Real.log_le_log (Real.exp_pos _) (hbound.trans hx)
  rw [Real.log_exp] at hlog
  have hmul : Real.log a ≤ Real.log x * (q - 1) :=
    (div_le_iff₀ (sub_pos.mpr hq)).mp hlog
  have hla : Real.log (x * a) ≤ q * Real.log x := by
    rw [Real.log_mul hx0.ne' ha0.ne']
    linarith
  have h0 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hx1 ha.le)
  rw [← hq2, ← mul_pow]
  exact pow_le_pow_left₀ h0 hla 2

theorem phi_nonneg (hφ0 : ∀ x ≥ 1, 0 ≤ φ x) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ Phi φ I x :=
  div_nonneg (add_nonneg zero_le_one (hφ0 _ hx)) (Real.sqrt_nonneg _)

theorem phi_mono (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (ht : AntitoneOn I (Ici 1)) (ht0 : ∀ x ≥ 1, 0 < I x) :
    MonotoneOn (Phi φ I) (Ici 1) := by
  intro x hx y hy hxy
  have ht' := Real.sqrt_le_sqrt (ht hx hy hxy)
  exact (div_le_div_of_nonneg_right (add_le_add_right (hφ hx hy hxy) 1)
    (Real.sqrt_nonneg (I x))).trans
    (div_le_div_of_nonneg_left (add_nonneg zero_le_one (hφ0 _ hy))
      (Real.sqrt_pos.2 (ht0 _ hy)) ht')

/-- The offset has to cover the previous generation, even for a jump of
the monotone weight at the very top of the frequency range. -/
theorem shift_freq (hR : 0 ≤ R) (ha : 1 ≤ a) (hk : 1 ≤ k) (hshift : C ≤ a ^ (k - 1))
    {l : ℕ} (hl : 1 ≤ l) : C * freq R a l ≤ freq R a (l - 1 + k) := by
  rw [show l - 1 + k = l + (k - 1) by omega, freq_add, mul_comm C]
  exact mul_le_mul_of_nonneg_left hshift (hR.trans (le_freq hR ha l))

theorem weight_le_long (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (ht : AntitoneOn I (Ici 1)) (ht0 : ∀ x ≥ 1, 0 < I x)
    (ha : 1 < a) (hC : 1 ≤ C) (hk : 1 ≤ k) (hshift : C ≤ a ^ (k - 1))
    (hR : 1 ≤ R) (l : ℕ) (hl : 1 ≤ l) (n : ℝ) (hn : 1 ≤ n) (hn' : n ≤ C * freq R a l) :
    φ n ≤ Real.sqrt (I (freq R a l)) * long γ φ I R a C k (l - 1) := by
  let x := freq R a (l - 1 + k)
  have hl1 := one_le_freq hR ha.le l
  have hshift' : C * freq R a l ≤ x :=
    shift_freq (zero_le_one.trans hR) ha.le hk hshift hl
  have hle : freq R a l ≤ x :=
    (le_mul_of_one_le_left (zero_le_one.trans hl1) hC).trans hshift'
  have hx1 := hl1.trans hle
  have hpos := (Real.sqrt_pos.2 (ht0 _ hx1)).ne'
  have hx0 : 0 ≤ C * freq R a (l - 1) := mul_nonneg (zero_le_one.trans hC)
    (zero_le_one.trans (one_le_freq hR ha.le _))
  have hs : 0 ≤ short γ R a C (l - 1) :=
    add_nonneg (add_nonneg zero_le_one (hγ0 _ hx0)) (sq_nonneg _)
  calc
    φ n ≤ φ x := hφ hn hx1 (hn'.trans hshift')
    _ ≤ 1 + φ x := le_add_of_nonneg_left zero_le_one
    _ = Real.sqrt (I x) * Phi φ I x := by
      rw [Phi, mul_comm, div_mul_cancel₀ _ hpos]
    _ ≤ Real.sqrt (I (freq R a l)) * long γ φ I R a C k (l - 1) :=
      mul_le_mul (Real.sqrt_le_sqrt (ht hl1 hx1 hle)) (le_add_of_nonneg_left hs)
        (phi_nonneg hφ0 hx1) (Real.sqrt_nonneg _)


/-- Conditions H1 and H2, together with the estimate needed for all
positive exponential radii in the class of the initial data. The pointwise
form of H2 includes the upper endpoint `C * freq R a j`, where the
supremum is attained. -/
theorem growth_eventually (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (ht : AntitoneOn I (Ici 1)) (ht0 : ∀ x ≥ 1, 0 < I x)
    (ha : 1 < a) (hC : 1 ≤ C) (hk : 1 ≤ k) (hshift : C ≤ a ^ (k - 1))
    (hθ : 0 < θ) (hθ' : θ < 1)
    (hregular : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)) :
    ∀ᶠ R : ℝ in atTop,
      (∀ j : ℕ, 1 ≤ ups γ R a C j ∧
        ups γ R a C j ≤ ups γ R a C (j + 1) ∧
        ups γ R a C (j + 1) ≤ a * ups γ R a C j ∧
        short γ R a C j ≤ short γ R a C (j + 1) ∧
        short γ R a C (j + 1) ≤ a ^ θ * short γ R a C j ∧
        short γ R a C j ≤ long γ φ I R a C k j ∧
        long γ φ I R a C k j ≤ long γ φ I R a C k (j + 1) ∧
        (∀ x, 0 ≤ x → x ≤ C * freq R a j → 1 + γ x ≤ ups γ R a C j) ∧
        ups γ R a C j + Real.log (freq R a j) ^ 2 ≤ short γ R a C j) ∧
      (∀ l : ℕ, 1 ≤ l → ∀ n : ℝ, 1 ≤ n → n ≤ C * freq R a l →
        φ n ≤ Real.sqrt (I (freq R a l)) * long γ φ I R a C k (l - 1)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), log_sq_growth ha hθ] with R hR hlog
  refine ⟨?_, weight_le_long hγ0 hφ hφ0 ht ht0 ha hC hk hshift hR⟩
  intro j
  have hR0 := zero_le_one.trans hR
  have hC0 := zero_le_one.trans hC
  have hfreq := one_le_freq hR ha.le
  have hfmono := freq_mono hR0 ha.le
  have hstep := hfmono (Nat.le_succ j)
  have hcf : 1 ≤ C * freq R a j := one_le_mul_of_one_le_of_one_le hC (hfreq _)
  have hcf0 := zero_le_one.trans hcf
  have hcstep := mul_le_mul_of_nonneg_left hstep hC0
  have hu : 1 ≤ ups γ R a C j := le_add_of_nonneg_right (hγ0 _ hcf0)
  have hu' : ups γ R a C j ≤ ups γ R a C (j + 1) :=
    add_le_add_right (hγ hcf0 (hcf0.trans hcstep) hcstep) 1
  have huθ : ups γ R a C (j + 1) ≤ a ^ θ * ups γ R a C j := by
    rw [ups, freq_succ, ← mul_assoc]
    exact regular_step hγ0 hregular ha.le hcf
  have hpow : a ^ θ ≤ a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha.le hθ'.le
  have hs : short γ R a C j ≤ short γ R a C (j + 1) :=
    add_le_add hu' (pow_le_pow_left₀ (Real.log_nonneg (hfreq _))
      (Real.log_le_log (zero_lt_one.trans_le (hfreq _)) hstep) 2)
  have hsθ : short γ R a C (j + 1) ≤ a ^ θ * short γ R a C j := by
    have hl := hlog (freq R a j) (le_freq hR0 ha.le j)
    rw [← freq_succ] at hl
    rw [short, short, mul_add]
    exact add_le_add huθ hl
  have hφstep := phi_mono hφ hφ0 ht ht0 (hfreq (j + k)) (hfreq (j + 1 + k))
    (hfmono (Nat.add_le_add_right (Nat.le_succ j) k))
  exact ⟨hu, hu', huθ.trans (mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hu)),
    hs, hsθ, le_add_of_nonneg_right (phi_nonneg hφ0 (hfreq _)), add_le_add hs hφstep,
    fun _ hx hx' => add_le_add_right (hγ hx hcf0 hx') 1, le_rfl⟩

end Damping.Waits
