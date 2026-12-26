module

public import Damping.Waits
public import Damping.GrowthEpsilon

@[expose] public section

/-!
# Schedules for the common induction

This is the part of (H1)–(H3) used in the weight argument. The growth
bound on the short waits is needed elsewhere. The corollary
'Family.of_admissible' instantiates the hypotheses with the concrete
waits of §3. The error radii and physical time units are distinguished.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Filter Real
open scoped Topology

structure Schedule (a R : ℝ) (U S H : ℕ → ℝ) : Prop where
  growth : 1 < a
  scale : 1 ≤ R
  one : ∀ j, 1 ≤ U j
  Umono : Monotone U
  step : ∀ j, U (j+1) ≤ a * U j
  Smono : Monotone S
  Hmono : Monotone H
  lower : ∀ j, U j + log (freq R a j) ^ 2 ≤ S j
  upper : ∀ j, S j ≤ H j
  finite : Summable (fun j => H j * U j / freq R a j)

def total (a R : ℝ) (U H : ℕ → ℝ) : ℝ :=
  ∑' j, H (j+1) * err U R a j

def delta (α : ℝ) (S : ℕ → ℝ) (K M : ℕ) : ℝ :=
  exp (-(α/16) * S (M/4 - (K+2)))

theorem delta_pos (α : ℝ) (S : ℕ → ℝ) (K M : ℕ) :
    0 < delta α S K M := exp_pos _

variable {a R α : ℝ} {U S H : ℕ → ℝ} {K M W : ℕ}

namespace Schedule

theorem apos (h : Schedule a R U S H) : 0 < a := zero_lt_one.trans h.growth
theorem rpos (h : Schedule a R U S H) : 0 < R := zero_lt_one.trans_le h.scale

theorem log_sq (h : Schedule a R U S H) (j : ℕ) : log (freq R a j) ^ 2 ≤ S j :=
  (le_add_of_nonneg_left (zero_le_one.trans (h.one j))).trans (h.lower _)

theorem Sle (h : Schedule a R U S H) (j : ℕ) : 1 ≤ S j :=
  (h.one j).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.lower j))

theorem Hle (h : Schedule a R U S H) (j : ℕ) : 1 ≤ H j :=
  (h.Sle _).trans (h.upper _)

theorem Hnonneg (h : Schedule a R U S H) (j : ℕ) : 0 ≤ H j := zero_le_one.trans (h.Hle _)

theorem errpos (h : Schedule a R U S H) (j : ℕ) : 0 < err U R a j :=
  err_pos h.rpos h.growth h.one j

theorem err_anti (h : Schedule a R U S H) : Antitone (err U R a) :=
  antitone_nat_of_succ_le fun j =>
    (err_step (U := U) h.rpos h.growth (fun i => ⟨h.Umono (Nat.le_succ _), h.step i⟩) j).2

theorem err_shift (h : Schedule a R U S H) {i j : ℕ} (hij : i ≤ j) :
    err U R a i ≤ a ^ (j-i) * err U R a j := by
  simpa only [Nat.add_sub_of_le hij] using err_le_shift h.rpos h.growth h.Umono i (j-i)

theorem finite_shift (h : Schedule a R U S H) :
    Summable (fun j => H (j+1) * err U R a j) :=
  (shifted_cost h.rpos h.growth h.one h.Umono h.Hnonneg h.finite 1).1

theorem nonneg (h : Schedule a R U S H) (j : ℕ) : 0 ≤ H (j+1) * err U R a j :=
  mul_nonneg (h.Hnonneg _) (h.errpos _).le

theorem total_nonneg (h : Schedule a R U S H) : 0 ≤ total a R U H :=
  tsum_nonneg h.nonneg

theorem term_le (h : Schedule a R U S H) (j : ℕ) : H (j+1) * err U R a j ≤ total a R U H :=
  h.finite_shift.le_tsum j (fun i _ => h.nonneg i)

theorem err_le (h : Schedule a R U S H) (j : ℕ) : err U R a j ≤ total a R U H :=
  (le_mul_of_one_le_left (h.errpos j).le (h.Hle _)).trans (h.term_le j)

theorem long_le (h : Schedule a R U S H) (hD : total a R U H ≤ 1) (j : ℕ) :
    H j ≤ freq R a j := by
  have hp := freq_pos h.rpos h.apos j
  have h1 := (h.term_le j).trans hD
  rw [err, ← mul_div_assoc, div_le_iff₀ hp, one_mul] at h1
  exact (h.Hmono (Nat.le_succ j)).trans
    ((le_mul_of_one_le_right (h.Hnonneg _) (h.one _)).trans h1)

theorem recent (h : Schedule a R U S H) (hα : 0 < α) {l : ℕ} (hl : M/4 ≤ l+K+2) :
    cutoff α S l ^ ((1 : ℝ)/4) ≤ delta α S K M := by
  rw [cutoff, delta, Real.rpow_def_of_pos (exp_pos _), log_exp, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left
    (h.Smono (show M/4 - (K+2) ≤ l by omega)) hα.le]

end Schedule

/-- These bounds are established simultaneously for every generation
before any of the integer waits are chosen. -/
structure Ready (a R α : ℝ) (U S H : ℕ → ℝ) (K : ℕ) : Prop
    extends Schedule a R U S H where
  alpha : 0 < α
  small : total a R U H ≤ 1
  separation : ∃ L : ℕ, 2 * log a ≤ α * L ∧ (L : ℝ) ≤ 8 * S 0
  floor : ∀ M, delta α S K M ≤ err U R a (M/4+1) ^ 2

variable {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

/-- Both finiteness and the limit in (H3) are explicit, since a
divergent real-valued series has default sum zero. -/
structure Family (a : ℝ) (𝒰 𝒮 ℋ : ℝ → ℕ → ℝ) : Prop where
  growth : 1 < a
  schedules : ∀ᶠ R : ℝ in atTop, Schedule a R (𝒰 R) (𝒮 R) (ℋ R)
  small : Tendsto (fun R => ∑' j, ℋ R j * 𝒰 R j / freq R a j) atTop (𝓝 0)

namespace Family

theorem of_admissible {γ φ : ℝ → ℝ} {C θ : ℝ} {k : ℕ} (ha : 1 < a)
    (h : Damping.Waits.Admissible γ φ a C θ k) :
    Family a (fun R => ups γ R a C) (fun R => short γ R a C)
      (fun R => long γ φ (tail γ φ) R a C k) := by
  refine ⟨ha, ?_, h.2.2⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h.1] with R hR hh
  have hj := hh.1
  exact ⟨ha, hR, fun j => (hj j).1,
    monotone_nat_of_le_succ (fun j => (hj j).2.1), fun j => (hj j).2.2.1,
    monotone_nat_of_le_succ (fun j => (hj j).2.2.2.1),
    monotone_nat_of_le_succ (fun j => (hj j).2.2.2.2.2.2.1),
    fun j => (hj j).2.2.2.2.2.2.2.2, fun j => (hj j).2.2.2.2.2.1, h.2.1 R hR⟩

theorem total_tendsto (h : Family a 𝒰 𝒮 ℋ) :
    Tendsto (fun R => total a R (𝒰 R) (ℋ R)) atTop (𝓝 0) :=
  (shifted_small h.growth
    (h.schedules.mono fun _ t => ⟨t.one, t.Umono, t.Hnonneg⟩)
    (h.schedules.mono fun _ t => t.finite) h.small 1).2.1

theorem log_sq (h : Family a 𝒰 𝒮 ℋ) :
    ∀ᶠ R : ℝ in atTop, ∀ j, log (freq R a j) ^ 2 ≤ 𝒮 R j :=
  h.schedules.mono fun _ t => t.log_sq

theorem lower_zero (h : Family a 𝒰 𝒮 ℋ) :
    Tendsto (fun R => 𝒮 R 0) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ Real.tendsto_log_atTop
  filter_upwards [h.log_sq, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with R hR hlog
  have hh := hR 0
  simp only [freq, pow_zero, mul_one] at hh
  exact (le_self_pow₀ hlog (by decide : (2 : ℕ) ≠ 0)).trans hh

theorem ready (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (K : ℕ) :
    ∀ᶠ R : ℝ in atTop, Ready a R α (𝒰 R) (𝒮 R) (ℋ R) K := by
  let L := ⌈2 * log a / α⌉₊
  have hL : 2 * log a ≤ α * (L : ℝ) := by
    rw [mul_comm α, ← div_le_iff₀ hα]
    exact Nat.le_ceil _
  have he := exp_le_freq_pow h.growth h.log_sq (show 0 < α / 16 by positivity) 4
  filter_upwards [h.schedules, h.total_tendsto.eventually_le_const zero_lt_one,
    h.lower_zero.eventually (eventually_ge_atTop (L : ℝ)), he,
    eventually_ge_atTop (a ^ (K+3))] with R t hD hS hb hR
  refine ⟨t, hα, hD, ⟨L, hL, hS.trans
    (le_mul_of_one_le_left (Nat.cast_nonneg L |>.trans hS) (by norm_num))⟩, ?_⟩
  intro M
  let j := M/4+1
  let q := M/4 - (K+2)
  have hq := freq_pos t.rpos t.apos q
  have hj := freq_pos t.rpos t.apos j
  have hqj : freq R a j ≤ freq R a q ^ 2 := by
    apply (freq_mono t.rpos.le t.growth.le (show j ≤ q + (K+3) by unfold j q; omega)).trans
    rw [freq_add, sq]
    exact mul_le_mul_of_nonneg_left (hR.trans (le_freq t.rpos.le t.growth.le q)) hq.le
  have h4 := hb q
  rw [Real.rpow_neg hq.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h4
  apply h4.trans
  calc
    _ = ((freq R a q ^ 2)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
    _ ≤ (freq R a j)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ hj hqj) 2
    _ ≤ _ := pow_le_pow_left₀ (inv_pos.mpr hj).le (clock_le_err t.rpos t.growth t.one j) 2

end Family
end Kirchhoff.Unified.Stage

