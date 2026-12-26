module

public import Weights.WaitSeries
public import Weights.TailIntegralExact

@[expose] public section

/-!
# Waiting times for a monotone weight of finite integral

All labels use one fixed shift. The comparison with the target weight
holds for every frequency in the indicated interval, including a full
spectral cluster when its upper endpoint lies there.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory
open scoped Topology

/-- The positive auxiliary term is also used when the original weight vanishes. -/
def augmented (φ : ℝ → ℝ) (x : ℝ) := φ x + x ^ (2 / 3 : ℝ)

/-- Long waits at the selected marks. -/
def wait (φ : ℝ → ℝ) (a : ℝ) (k : ℕ) (R : ℝ) (j : ℕ) :=
  boost (augmented φ) (scale R a (j+k))

variable {φ : ℝ → ℝ} {a R : ℝ} {k : ℕ}

theorem augmented_pos (hn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ φ x) :
    ∀ x ∈ Ici (1 : ℝ), 0 < augmented φ x := by
  intro x hx
  exact add_pos_of_nonneg_of_pos (hn x hx) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)

theorem augmented_mono (hm : MonotoneOn φ (Ici 1)) : MonotoneOn (augmented φ) (Ici 1) :=
  fun _ hx _ hy hxy => add_le_add (hm hx hy hxy)
    (Real.rpow_le_rpow (zero_le_one.trans hx) hxy (by norm_num))

theorem augmented_integrable (hf : IntegrableOn (fun x => φ x / x^2) (Ici 1)) :
    IntegrableOn (fun x => augmented φ x / x^2) (Ici 1) := by
  have hi : IntegrableOn (fun x : ℝ => x ^ ((2 / 3 : ℝ) - ((2 : ℕ) : ℝ))) (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  refine (hf.add hi).congr_fun ?_ measurableSet_Ici
  intro x hx
  simp only [Pi.add_apply, augmented, add_div,
    Real.rpow_sub_natCast (zero_lt_one.trans_le hx).ne']

theorem wait_pos (hn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ φ x)
    (hf : IntegrableOn (fun x => φ x / x^2) (Ici 1)) (ha : 1 < a)
    (k : ℕ) (hR : 1 ≤ R) (j : ℕ) : 0 < wait φ a k R j :=
  boost_pos (augmented_pos hn) (augmented_integrable hf) (one_le_scale hR ha _)

theorem wait_mono (hn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ φ x) (hm : MonotoneOn φ (Ici 1))
    (hf : IntegrableOn (fun x => φ x / x^2) (Ici 1)) (ha : 1 < a)
    (k : ℕ) (hR : 1 ≤ R) : Monotone (wait φ a k R) := by
  intro i j hij
  exact boost_monotoneOn (augmented_pos hn) (augmented_mono hm) (augmented_integrable hf)
    (one_le_scale hR ha _) (one_le_scale hR ha _)
    (scale_mono hR ha (Nat.add_le_add_right hij k))

theorem sqrt_le_wait (hn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ φ x)
    (hf : IntegrableOn (fun x => φ x / x^2) (Ici 1)) (ha : 1 < a)
    (k : ℕ) (hR : 1 ≤ R) (hI : tail (augmented φ) R ≤ 1) (j : ℕ) :
    Real.sqrt (scale R a j) ≤ wait φ a k R j := by
  have hp := augmented_pos hn
  have hi := augmented_integrable hf
  have hx := one_le_scale hR ha (j + k)
  have hm := tail_antitoneOn hp hi hR hx (le_scale hR ha _)
  have hd : Real.sqrt (tail (augmented φ) (scale R a (j + k))) ≤ 1 :=
    (Real.sqrt_le_sqrt (hm.trans hI)).trans_eq Real.sqrt_one
  calc
    _ ≤ Real.sqrt (scale R a (j + k)) :=
      Real.sqrt_le_sqrt (scale_mono hR ha (Nat.le_add_right j k))
    _ ≤ scale R a (j + k) ^ (2 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ ≤ augmented φ (scale R a (j + k)) := le_add_of_nonneg_left (hn _ hx)
    _ ≤ _ := le_div_self (hp _ hx).le (Real.sqrt_pos.mpr (tail_pos hp hi hx)) hd

/-- (W1). Only the threshold on R depends on the tail of the given weight. -/
theorem wait_W1 (hn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ φ x) (hm : MonotoneOn φ (Ici 1))
    (hf : IntegrableOn (fun x => φ x / x^2) (Ici 1)) (ha : 1 < a) (k : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ j, Real.sqrt (scale R a j) ≤ wait φ a k R j ∧
      wait φ a k R j ≤ wait φ a k R (j + 1) := by
  have h := (tendsto_tail (augmented_integrable hf)).eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with R hR hI j
  exact ⟨sqrt_le_wait hn hf ha k hR hI j, wait_mono hn hm hf ha k hR j.le_succ⟩

/-- Quantitative form of (W2), including genuine summability. -/
theorem wait_cost (hn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ φ x) (hm : MonotoneOn φ (Ici 1))
    (hf : IntegrableOn (fun x => φ x / x^2) (Ici 1)) (ha : 1 < a)
    (k : ℕ) (hR : 1 ≤ R) :
    Summable (fun j => wait φ a k R j / scale R a j) ∧
      (∑' j, wait φ a k R j / scale R a j) ≤
        (a ^ (k + 1) / (a - 1)) * (2 * Real.sqrt (tail (augmented φ) R)) := by
  have hp := augmented_pos hn
  have hi := augmented_integrable hf
  rw [← tail_boost hp hi hR]
  exact sampling_bound (fun _ hx => (boost_pos hp hi hx).le)
    (boost_monotoneOn hp (augmented_mono hm) hi) (boost_integrable hp hi) hR ha k

/-- The bound tends to zero with the initial scale, for each fixed shift. -/
theorem wait_W2 (hn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ φ x) (hm : MonotoneOn φ (Ici 1))
    (hf : IntegrableOn (fun x => φ x / x^2) (Ici 1)) (ha : 1 < a) (k : ℕ) :
    Tendsto (fun R => ∑' j, wait φ a k R j / scale R a j) atTop (𝓝 0) := by
  have hp := augmented_pos hn
  have hi := augmented_integrable hf
  exact sampling_tendsto_zero (fun _ hx => (boost_pos hp hi hx).le)
    (boost_monotoneOn hp (augmented_mono hm) hi) (boost_integrable hp hi) ha k

/-- Comparison at every point of a spectral cluster, including its endpoints.
The shift at least one ensures that the small factor is taken at generation j+1. -/
theorem weight_le_wait (hn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ φ x) (hm : MonotoneOn φ (Ici 1))
    (hf : IntegrableOn (fun x => φ x / x^2) (Ici 1)) (ha : 1 < a)
    (hk : 1 ≤ k) (hR : 1 ≤ R) {j : ℕ} {ω : ℝ}
    (hω : 1 ≤ ω) (hu : ω ≤ scale R a (j + k)) :
    φ ω ≤ Real.sqrt (tail (augmented φ) (scale R a (j + 1))) * wait φ a k R j := by
  have hp := augmented_pos hn
  have hi := augmented_integrable hf
  have hx := one_le_scale hR ha (j + k)
  have hd := Real.sqrt_pos.mpr (tail_pos hp hi hx)
  have ht := tail_antitoneOn hp hi (one_le_scale hR ha _) hx
    (scale_mono hR ha (Nat.add_le_add_left hk j))
  calc
    φ ω ≤ φ (scale R a (j + k)) := hm hω hx hu
    _ ≤ augmented φ (scale R a (j + k)) :=
      le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans hx) _)
    _ = Real.sqrt (tail (augmented φ) (scale R a (j + k))) * wait φ a k R j := by
      rw [wait, boost, mul_div_cancel₀ _ hd.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (wait_pos hn hf ha k hR j).le

theorem wait_factor_tendsto_zero (hf : IntegrableOn (fun x => φ x / x^2) (Ici 1))
    (ha : 1 < a) (hR : 1 ≤ R) :
    Tendsto (fun j => Real.sqrt (tail (augmented φ) (scale R a (j + 1)))) atTop (𝓝 0) := by
  have h := ((tendsto_tail (augmented_integrable hf)).comp
    ((tendsto_scale hR ha).comp (tendsto_add_atTop_nat 1))).sqrt
  simpa only [Real.sqrt_zero, Function.comp_def] using h

/-- An upper frequency constant chosen independently of j and R determines
one integer shift for the whole cascade. -/
theorem exists_wait_shift (ha : 1 < a) (C : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ R ≥ (1:ℝ), ∀ j : ℕ,
      C * scale R a (j+1) ≤ scale R a (j+k) := by
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually
    (eventually_ge_atTop C)).exists
  refine ⟨m+1, Nat.succ_pos _, fun R hR j => ?_⟩
  rw [show j + (m+1) = (j+1) + m by omega, scale_add R a (j+1) m, mul_comm C]
  exact mul_le_mul_of_nonneg_left hm (scale_pos hR ha _).le

end Kirchhoff.Weights
