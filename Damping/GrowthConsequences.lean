module

public import Damping.GrowthBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Consequences of admissibility

In this file `U` stands for Υ. The error scale `err U R a j` includes Υ,
whereas the physical clock is always scaled by the reciprocal frequency.
Every estimate on a series includes a summability proof.
-/

noncomputable section

namespace Damping.Waits

open Filter Set
open scoped Topology

variable {γ : ℝ → ℝ} {R a C : ℝ} {U H S : ℕ → ℝ}

/-- The exact supremum in H2 is attained even without continuity. -/
theorem ups_eq_sup (hγ : MonotoneOn γ (Ici 0)) (hR : 1 ≤ R)
    (ha : 1 ≤ a) (hC : 1 ≤ C) (j : ℕ) :
    ups γ R a C j = 1 + sSup (γ '' Icc 0 (C * freq R a j)) := by
  have hx := zero_le_one.trans (one_le_mul_of_one_le_of_one_le hC (one_le_freq hR ha j))
  change 1 + γ (C * freq R a j) = _
  have hm : IsGreatest (γ '' Icc 0 (C * freq R a j)) (γ (C * freq R a j)) := by
    refine ⟨⟨_, ⟨hx, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, hx', rfl⟩
    exact hγ hx'.1 hx hx'.2
  rw [hm.csSup_eq]

/-- The small quantity ϱ in `eq:vr`. -/
def err (U : ℕ → ℝ) (R a : ℝ) (j : ℕ) : ℝ := U j / freq R a j

theorem clock_le_err (hR : 0 < R) (ha : 1 < a) (hU : ∀ j, 1 ≤ U j) (j : ℕ) :
    (freq R a j)⁻¹ ≤ err U R a j := by
  rw [← one_div, err]
  exact div_le_div_of_nonneg_right (hU j) (freq_pos hR (zero_lt_one.trans ha) j).le

theorem err_pos (hR : 0 < R) (ha : 1 < a) (hU : ∀ j, 1 ≤ U j) (j : ℕ) :
    0 < err U R a j :=
  div_pos (zero_lt_one.trans_le (hU j)) (freq_pos hR (zero_lt_one.trans ha) j)

/-- Comparing generations via monotonicity of Υ. -/
theorem err_le_shift (hR : 0 < R) (ha : 1 < a) (hU : Monotone U) (j k : ℕ) :
    err U R a j ≤ a ^ k * err U R a (j + k) := by
  have ha0 := zero_lt_one.trans ha
  have hpk := pow_pos ha0 k
  have hfj := freq_pos hR ha0 j
  calc
    err U R a j ≤ U (j + k) / freq R a j :=
      div_le_div_of_nonneg_right (hU (Nat.le_add_right j k)) hfj.le
    _ = a ^ k * err U R a (j + k) := by
      rw [err, freq_add]
      field_simp

theorem err_step (hR : 0 < R) (ha : 1 < a)
    (hU : ∀ j, U j ≤ U (j + 1) ∧ U (j + 1) ≤ a * U j) (j : ℕ) :
    a⁻¹ * err U R a j ≤ err U R a (j + 1) ∧ err U R a (j + 1) ≤ err U R a j := by
  have ha0 := zero_lt_one.trans ha
  have hfj := freq_pos hR ha0 j
  constructor
  · rw [inv_mul_le_iff₀ ha0]
    simpa only [pow_one] using err_le_shift hR ha (monotone_nat_of_le_succ fun n =>
      (hU n).1) j 1
  · rw [err, freq_succ]
    calc
      U (j + 1) / (freq R a j * a) ≤ a * U j / (freq R a j * a) :=
        div_le_div_of_nonneg_right (hU j).2 (mul_pos hfj ha0).le
      _ = err U R a j := by
        rw [err]
        field_simp

theorem cost_nonneg (hR : 0 < R) (ha : 1 < a)
    (hU : ∀ j, 1 ≤ U j) (hH : ∀ j, 0 ≤ H j) (j : ℕ) :
    0 ≤ H j * U j / freq R a j :=
  div_nonneg (mul_nonneg (hH j) (zero_le_one.trans (hU j)))
    (freq_pos hR (zero_lt_one.trans ha) j).le

theorem cost_le_total (hR : 0 < R) (ha : 1 < a)
    (hU : ∀ j, 1 ≤ U j) (hH : ∀ j, 0 ≤ H j)
    (hs : Summable (fun j => H j * U j / freq R a j)) (j : ℕ) :
    H j * err U R a j ≤ ∑' i, H i * U i / freq R a i := by
  rw [err, ← mul_div_assoc]
  exact hs.le_tsum j fun i _ => cost_nonneg hR ha hU hH i

/-- H3 forces all individual waits below their own frequency scale once
the total cost is at most one. -/
theorem wait_le_freq (hR : 0 < R) (ha : 1 < a)
    (hU : ∀ j, 1 ≤ U j) (hH : ∀ j, 0 ≤ H j)
    (hs : Summable (fun j => H j * U j / freq R a j))
    (hsmall : ∑' j, H j * U j / freq R a j ≤ 1) (j : ℕ) :
    H j ≤ freq R a j := by
  have h := (cost_le_total hR ha hU hH hs j).trans hsmall
  rw [err, ← mul_div_assoc, div_le_iff₀ (freq_pos hR (zero_lt_one.trans ha) j), one_mul] at h
  exact (le_mul_of_one_le_right (hH j) (hU j)).trans h

/-- Moving the long-wait index forward by any *fixed* number of steps.
The comparison loses a geometric factor, independent of the ratios of
successive long waits. The first inequality need not be an equality. -/
theorem shifted_cost (hR : 0 < R) (ha : 1 < a)
    (hU : ∀ j, 1 ≤ U j) (hmono : Monotone U) (hH : ∀ j, 0 ≤ H j)
    (hs : Summable (fun j => H j * U j / freq R a j)) (k : ℕ) :
    Summable (fun j => H (j + k) * err U R a j) ∧
    Summable (fun j => H (j + k) * err U R a (j + k)) ∧
    (∑' j, H (j + k) * err U R a j) ≤ a ^ k * ∑' j, H (j + k) * err U R a (j + k) ∧
    (∑' j, H (j + k) * err U R a (j + k)) ≤ ∑' j, H j * U j / freq R a j := by
  have hinj : Function.Injective (fun j : ℕ => j + k) := fun _ _ h => Nat.add_right_cancel h
  have hs' : Summable (fun j => H (j + k) * err U R a (j + k)) := by
    simpa only [Function.comp_def, err, mul_div_assoc] using hs.comp_injective hinj
  have hscaled := hs'.mul_left (a ^ k)
  have hle (j : ℕ) : H (j + k) * err U R a j ≤ a ^ k * (H (j + k) * err U R a (j + k)) := by
    rw [mul_left_comm (a ^ k)]
    exact mul_le_mul_of_nonneg_left (err_le_shift hR ha hmono j k) (hH _)
  have hs0 : Summable (fun j => H (j + k) * err U R a j) :=
    .of_nonneg_of_le (fun j => mul_nonneg (hH _) (err_pos hR ha hU j).le) hle hscaled
  refine ⟨hs0, hs', ?_, ?_⟩
  · rw [← hs'.tsum_mul_left]
    exact hs0.tsum_le_tsum hle hscaled
  · simpa only [Function.comp_def, err, mul_div_assoc] using
      tsum_comp_le_tsum_of_inj hs (cost_nonneg hR ha hU hH) hinj

/-- The physical duration of one generation uses `1 / λ_j`. -/
theorem shifted_time (hR : 0 < R) (ha : 1 < a)
    (hU : ∀ j, 1 ≤ U j) (hmono : Monotone U) (hH : ∀ j, 0 ≤ H j)
    (hs : Summable (fun j => H j * U j / freq R a j)) (k : ℕ) :
    Summable (fun j => H (j + k) / freq R a j) ∧
    (∑' j, H (j + k) / freq R a j) ≤ ∑' j, H (j + k) * err U R a j := by
  have he := (shifted_cost hR ha hU hmono hH hs k).1
  have hle (j : ℕ) : H (j + k) / freq R a j ≤ H (j + k) * err U R a j := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (clock_le_err hR ha hU j) (hH _)
  have ht : Summable (fun j => H (j + k) / freq R a j) :=
    .of_nonneg_of_le (fun j => div_nonneg (hH _) (freq_pos hR (zero_lt_one.trans ha) j).le)
      hle he
  exact ⟨ht, ht.tsum_le_tsum hle he⟩


section Families

variable {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

/-- Uniform smallness in the generation index, including the damping
factor itself and its product with a long wait. -/
theorem uniform_cost_small (ha : 1 < a)
    (hseq : ∀ᶠ R : ℝ in atTop, ∀ j, 1 ≤ 𝒰 R j ∧ 1 ≤ ℋ R j)
    (hs : ∀ᶠ R : ℝ in atTop, Summable (fun j => ℋ R j * 𝒰 R j / freq R a j))
    (hsmall : Tendsto (fun R => ∑' j, ℋ R j * 𝒰 R j / freq R a j) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ j, 0 < err (𝒰 R) R a j ∧
      err (𝒰 R) R a j ≤ ℋ R j * err (𝒰 R) R a j ∧ ℋ R j * err (𝒰 R) R a j < δ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hseq, hs, hsmall.eventually (gt_mem_nhds hδ)]
    with R hR hseq' hs' hsmall'
  intro j
  have hu := fun i => (hseq' i).1
  have hh := fun i => zero_le_one.trans (hseq' i).2
  have hp := err_pos hR ha hu j
  exact ⟨hp, le_mul_of_one_le_left hp.le (hseq' j).2,
    (cost_le_total hR ha hu hh hs' j).trans_lt hsmall'⟩

/-- All pointwise comparisons from `eq:cons` hold for one common
lower threshold on `R`. -/
theorem cons_eventually (ha : 1 < a)
    (hseq : ∀ᶠ R : ℝ in atTop, ∀ j, 1 ≤ 𝒰 R j ∧ 𝒰 R j ≤ 𝒰 R (j + 1) ∧
      𝒰 R (j + 1) ≤ a * 𝒰 R j ∧ 𝒰 R j ≤ 𝒮 R j ∧ 𝒮 R j ≤ ℋ R j)
    (hs : ∀ᶠ R : ℝ in atTop, Summable (fun j => ℋ R j * 𝒰 R j / freq R a j))
    (hsmall : Tendsto (fun R => ∑' j, ℋ R j * 𝒰 R j / freq R a j) atTop (𝓝 0)) :
    ∀ᶠ R : ℝ in atTop, ∀ j, (freq R a j)⁻¹ ≤ err (𝒰 R) R a j ∧
      a⁻¹ * err (𝒰 R) R a j ≤ err (𝒰 R) R a (j + 1) ∧
      err (𝒰 R) R a (j + 1) ≤ err (𝒰 R) R a j ∧
      𝒰 R j ≤ 𝒮 R j ∧ 𝒮 R j ≤ ℋ R j ∧ ℋ R j ≤ freq R a j := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hseq, hs,
    hsmall.eventually (ge_mem_nhds zero_lt_one)] with R hR hseq' hs' hsmall'
  intro j
  have hu := fun i => (hseq' i).1
  have hh (i) : 0 ≤ ℋ R i :=
    ((zero_le_one.trans (hu i)).trans (hseq' i).2.2.2.1).trans (hseq' i).2.2.2.2
  have hstep := err_step (U := 𝒰 R) hR ha (fun i => ⟨(hseq' i).2.1, (hseq' i).2.2.1⟩) j
  exact ⟨clock_le_err hR ha hu j, hstep.1, hstep.2, (hseq' j).2.2.2.1, (hseq' j).2.2.2.2,
    wait_le_freq hR ha hu hh hs' hsmall' j⟩

/-- The shifted cost and the corresponding physical time are both
summable for large R and tend to zero as R tends to infinity. Setting
`k = 1` yields the last line of `eq:cons`. -/
theorem shifted_small (ha : 1 < a)
    (hseq : ∀ᶠ R : ℝ in atTop, (∀ j, 1 ≤ 𝒰 R j) ∧ Monotone (𝒰 R) ∧ (∀ j, 0 ≤ ℋ R j))
    (hs : ∀ᶠ R : ℝ in atTop, Summable (fun j => ℋ R j * 𝒰 R j / freq R a j))
    (hsmall : Tendsto (fun R => ∑' j, ℋ R j * 𝒰 R j / freq R a j) atTop (𝓝 0))
    (k : ℕ) :
    (∀ᶠ R : ℝ in atTop, Summable (fun j => ℋ R (j + k) * err (𝒰 R) R a j) ∧
      Summable (fun j => ℋ R (j + k) / freq R a j)) ∧
    Tendsto (fun R => ∑' j, ℋ R (j + k) * err (𝒰 R) R a j) atTop (𝓝 0) ∧
    Tendsto (fun R => ∑' j, ℋ R (j + k) / freq R a j) atTop (𝓝 0) := by
  have hp : ∀ᶠ R : ℝ in atTop,
      Summable (fun j => ℋ R (j + k) * err (𝒰 R) R a j) ∧
      Summable (fun j => ℋ R (j + k) / freq R a j) ∧
      0 ≤ (∑' j, ℋ R (j + k) / freq R a j) ∧
      (∑' j, ℋ R (j + k) / freq R a j) ≤ (∑' j, ℋ R (j + k) * err (𝒰 R) R a j) ∧
      (∑' j, ℋ R (j + k) * err (𝒰 R) R a j) ≤ a ^ k * ∑' j, ℋ R j * 𝒰 R j / freq R a j := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hseq, hs] with R hR hseq' hs'
    obtain ⟨hu, hm, hh⟩ := hseq'
    obtain ⟨hes, _, he, he'⟩ := shifted_cost hR ha hu hm hh hs' k
    obtain ⟨hts, ht⟩ := shifted_time hR ha hu hm hh hs' k
    have ha0 := zero_lt_one.trans ha
    exact ⟨hes, hts, tsum_nonneg (fun j => div_nonneg (hh _) (freq_pos hR ha0 j).le), ht,
      he.trans (mul_le_mul_of_nonneg_left he' (pow_nonneg ha0.le k))⟩
  have upper : Tendsto (fun R => a ^ k * ∑' j, ℋ R j * 𝒰 R j / freq R a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsmall.const_mul (a ^ k)
  refine ⟨hp.mono fun _ h => ⟨h.1, h.2.1⟩, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (hp.mono fun _ h => h.2.2.1.trans h.2.2.2.1) (hp.mono fun _ h => h.2.2.2.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (hp.mono fun _ h => h.2.2.1) (hp.mono fun _ h => h.2.2.2.1.trans h.2.2.2.2)

end Families
end Damping.Waits
