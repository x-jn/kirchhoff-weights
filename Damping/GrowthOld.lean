module

public import Damping.GrowthBand

@[expose] public section

/-!
# The old-mode exponent after addition of damping

The contribution of the short stays is a geometric tail with ratio
`a ^ θ / a`. Long stays enter through the additional Υ-weighted physical
time. The latter is estimated before absorbing the fixed prefactor.
-/

noncomputable section

namespace Damping.Waits

open Filter
open scoped Topology

variable {R a θ α C₂ : ℝ} {K : ℕ} {S H U : ℕ → ℝ}

/-- The physical duration of a short stay decreases geometrically. -/
theorem short_clock_step (hR : 0 < R) (ha : 1 < a)
    (hS : ∀ j, S (j + 1) ≤ a ^ θ * S j) (j : ℕ) :
    S (j + 1) / freq R a (j + 1) ≤ slowRatio a θ * (S j / freq R a j) := by
  have ha0 := zero_lt_one.trans ha
  have hf := freq_pos hR ha0 (j + 1)
  apply le_trans (div_le_div_of_nonneg_right (hS j) hf.le)
  rw [freq_succ, slowRatio, div_mul_div_comm, mul_comm a]

/-- The part of the old-mode exponent bounded by the bandwidth choice.
The tail starts at the first generation *after* the band. -/
theorem old_short_cost (hR : 0 < R) (ha : 1 < a) (hθ : θ < 1) (hC : 0 < C₂)
    (hK : C₂ * slowRatio a θ ^ (K + 1) / (1 - slowRatio a θ) ≤ α / 32)
    (hS0 : ∀ j, 0 ≤ S j) (hS : ∀ j, S (j + 1) ≤ a ^ θ * S j) (l : ℕ) :
    Summable (fun n => S (l + K + 1 + n) / freq R a (l + K + 1 + n)) ∧
    C₂ * freq R a l * (∑' n, S (l + K + 1 + n) / freq R a (l + K + 1 + n)) ≤
      α / 32 * S l := by
  let r := slowRatio a θ
  have hr : 0 < r := slowRatio_pos ha θ
  have hr' : r < 1 := slowRatio_lt_one ha hθ
  have hf := freq_pos hR (zero_lt_one.trans ha)
  let A := r ^ (K + 1) * (S l / freq R a l)
  have bound (n : ℕ) : S (l + K + 1 + n) / freq R a (l + K + 1 + n) ≤ r ^ n * A := by
    have h := geom_step_iterate (U := fun j => S j / freq R a j)
      hr.le (short_clock_step hR ha hS)
    have hband : S (l + K + 1) / freq R a (l + K + 1) ≤ A := by
      simpa only [Nat.add_assoc] using h l (K + 1)
    exact (h (l + K + 1) n).trans (mul_le_mul_of_nonneg_left hband (pow_nonneg hr.le _))
  have hg := (hasSum_geometric_of_lt_one hr.le hr').mul_right A
  have hsum := Summable.of_nonneg_of_le
    (fun _ => div_nonneg (hS0 _) (hf _).le) bound hg.summable
  refine ⟨hsum, ?_⟩
  have htail := (hsum.tsum_le_tsum bound hg.summable).trans_eq hg.tsum_eq
  apply le_trans (mul_le_mul_of_nonneg_left htail (mul_pos hC (hf l)).le)
  calc
    C₂ * freq R a l * ((1 - r)⁻¹ * A) =
        C₂ * r ^ (K + 1) / (1 - r) * S l := by
      have hfl := hf l
      have hd := sub_pos.mpr hr'
      unfold A
      field_simp
    _ ≤ α / 32 * S l := mul_le_mul_of_nonneg_right hK (hS0 l)

/-- Every tail of the physical time is bounded by the total cost in H3.
Monotonicity of the long waits is unnecessary in this estimate. -/
theorem physical_tail (hR : 0 < R) (ha : 1 < a)
    (hU : ∀ j, 1 ≤ U j) (hH : ∀ j, 0 ≤ H j)
    (hs : Summable (fun j => H j * U j / freq R a j)) (k : ℕ) :
    Summable (fun n => H (k + n) / freq R a (k + n)) ∧
      (∑' n, H (k + n) / freq R a (k + n)) ≤ ∑' j, H j * U j / freq R a j := by
  have hf := freq_pos hR (zero_lt_one.trans ha)
  have hle (i : ℕ) : H i / freq R a i ≤ H i * U i / freq R a i :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (hH _) (hU _)) (hf _).le
  have h0 (i : ℕ) := div_nonneg (hH i) (hf i).le
  have ht := Summable.of_nonneg_of_le h0 hle hs
  have hi : Function.Injective (fun n : ℕ => k + n) := fun _ _ h => Nat.add_left_cancel h
  exact ⟨ht.comp_injective hi, (tsum_comp_le_tsum_of_inj ht h0 hi).trans (ht.tsum_le_tsum hle hs)⟩

/-- A uniform lower bound for the short waits follows from H2. -/
theorem short_large {𝒮 : ℝ → ℕ → ℝ} (ha : 1 < a)
    (hs : ∀ᶠ R : ℝ in atTop, ∀ j, Real.log (freq R a j) ^ 2 ≤ 𝒮 R j) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ j, B ≤ 𝒮 R j := by
  filter_upwards [eventually_ge_atTop (Real.exp (|B| + 1)), hs] with R hR hs'
  have hR0 := (Real.exp_pos _).le.trans hR
  intro j
  have hlog := Real.log_le_log (Real.exp_pos _) (hR.trans (le_freq hR0 ha.le j))
  rw [Real.log_exp] at hlog
  apply le_trans _ (hs' j)
  linarith only [sq_nonneg (Real.log (freq R a j) - 1), hlog, le_abs_self B, abs_nonneg B]

/-- Lemma 4.3(ii) to the far-future bound. This is the scalar estimate
for its full right hand side, including the prefactor and the new term. -/
theorem old_cost (hR : 0 < R) (ha : 1 < a) (hθ : θ < 1) (hC : 0 < C₂) (hα : 0 < α)
    (hK : C₂ * slowRatio a θ ^ (K + 1) / (1 - slowRatio a θ) ≤ α / 32)
    (hU : ∀ j, 1 ≤ U j) (hUS : ∀ j, U j ≤ S j) (hH : ∀ j, 0 ≤ H j)
    (hS : ∀ j, S (j + 1) ≤ a ^ θ * S j)
    (hs : Summable (fun j => H j * U j / freq R a j))
    (hsmall : C₂ * (∑' j, H j * U j / freq R a j) ≤ α / 64)
    (l : ℕ) (hlog : Real.log C₂ ≤ α / 64 * S l) :
    Summable (fun n => S (l + K + 1 + n) / freq R a (l + K + 1 + n)) ∧
    Summable (fun n => H (l + K + 1 + n) / freq R a (l + K + 1 + n)) ∧
    C₂ * Real.exp
      (C₂ * freq R a l * (∑' n, S (l + K + 1 + n) / freq R a (l + K + 1 + n)) +
       C₂ * U l * (∑' n, H (l + K + 1 + n) / freq R a (l + K + 1 + n))) ≤
      Real.exp (α * S l / 16) := by
  have hu := fun j => zero_le_one.trans (hU j)
  have hs0 := fun j => (hu j).trans (hUS j)
  obtain ⟨hshort, hshort'⟩ := old_short_cost hR ha hθ hC hK hs0 hS l
  obtain ⟨hlong, hlong'⟩ := physical_tail hR ha hU hH hs (l + K + 1)
  have hadd : C₂ * U l * (∑' n, H (l + K + 1 + n) / freq R a (l + K + 1 + n)) ≤
      α / 64 * S l := by
    rw [mul_comm C₂, mul_assoc, mul_comm (α / 64)]
    have hb := (mul_le_mul_of_nonneg_left hlong' hC.le).trans hsmall
    exact (mul_le_mul_of_nonneg_left hb (hu l)).trans
      (mul_le_mul_of_nonneg_right (hUS l) (div_nonneg hα.le (by norm_num)))
  refine ⟨hshort, hlong, ?_⟩
  conv_lhs => lhs; rw [← Real.exp_log hC]
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hlog, hshort', hadd]


/-- The two numerical reserves in the old-mode estimate hold uniformly
in all choices of the label. -/
theorem old_cost_eventually {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (ha : 1 < a) (hθ : θ < 1) (hC : 0 < C₂) (hα : 0 < α)
    (hK : C₂ * slowRatio a θ ^ (K + 1) / (1 - slowRatio a θ) ≤ α / 32)
    (hseq : ∀ᶠ R : ℝ in atTop, ∀ j, 1 ≤ 𝒰 R j ∧ 𝒰 R j ≤ 𝒮 R j ∧ 0 ≤ ℋ R j ∧
      Real.log (freq R a j) ^ 2 ≤ 𝒮 R j ∧ 𝒮 R (j + 1) ≤ a ^ θ * 𝒮 R j)
    (hs : ∀ᶠ R : ℝ in atTop, Summable (fun j => ℋ R j * 𝒰 R j / freq R a j))
    (hsmall : Tendsto (fun R => ∑' j, ℋ R j * 𝒰 R j / freq R a j) atTop (𝓝 0)) :
    ∀ᶠ R : ℝ in atTop, ∀ l : ℕ,
      Summable (fun n => 𝒮 R (l + K + 1 + n) / freq R a (l + K + 1 + n)) ∧
      Summable (fun n => ℋ R (l + K + 1 + n) / freq R a (l + K + 1 + n)) ∧
      C₂ * Real.exp
        (C₂ * freq R a l * (∑' n, 𝒮 R (l + K + 1 + n) / freq R a (l + K + 1 + n)) +
         C₂ * 𝒰 R l * (∑' n, ℋ R (l + K + 1 + n) / freq R a (l + K + 1 + n))) ≤
        Real.exp (α * 𝒮 R l / 16) := by
  have hα64 : 0 < α / 64 := div_pos hα (by norm_num)
  have hlim : Tendsto (fun R => C₂ * ∑' j, ℋ R j * 𝒰 R j / freq R a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsmall.const_mul C₂
  have hlarge := short_large (𝒮 := 𝒮) ha
    (hseq.mono fun _ h j => (h j).2.2.2.1) (Real.log C₂ / (α / 64))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hseq, hs, hlim.eventually (ge_mem_nhds hα64),
    hlarge] with R hR hseq' hs' hsmall' hlarge'
  intro l
  exact old_cost hR ha hθ hC hα hK (fun j => (hseq' j).1) (fun j => (hseq' j).2.1)
    (fun j => (hseq' j).2.2.1) (fun j => (hseq' j).2.2.2.2)
    hs' hsmall' l ((div_le_iff₀' hα64).mp (hlarge' l))

end Damping.Waits
