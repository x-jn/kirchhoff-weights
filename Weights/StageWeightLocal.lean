module

public import Weights.StageWeightClock
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Localized node weights

The weight of a change made at the middle s_M is the sum of a decaying
part and a small floor δ_M.  The floor controls changes before a complete
old band and absorbs passive labels from recent generations.  The estimates
are uniform over every admissible schedule at the chosen initial scale.
-/

noncomputable section
namespace Kirchhoff.Weights.StageWeight

open Real Filter Finset
open scoped Topology

def eps (a R α : ℝ) (l : ℕ) : ℝ := exp (-(α / 4 * short a R l))

def delta (a R α : ℝ) (K M : ℕ) : ℝ :=
  exp (-(α / 16 * short a R (M/4 - (K+2))))

def fade (α : ℝ) (N s : ℕ) : ℝ := exp (-α * ((N - s : ℕ) : ℝ))

def tail (a R α : ℝ) (L : ℕ → ℕ) (M s : ℕ) : ℝ :=
  varrho a R (gen L s) * fade α (mark L M) s

/-- The weight in eq:weight. -/
def weight (a R α : ℝ) (K : ℕ) (L : ℕ → ℕ) (M s : ℕ) : ℝ :=
  tail a R α L M s + delta a R α K M

def stepFactor (a : ℝ) (L : ℕ → ℕ) (s : ℕ) : ℝ :=
  if gen L s = gen L (s+1) then 1 else a

/-- Successive ratios for the inverse, with the extra factor at a generation
change. The last chronological node has the outgoing generation number. -/
def Admissible (a α : ℝ) (L : ℕ → ℕ) (N : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ s ≤ N, 0 < w s) ∧ ∀ s < N,
    w (s+1) / w s ∈ Set.Icc ((stepFactor a L s)⁻¹ * exp (-α))
      (stepFactor a L s * exp α)

/-- Two scale inequalities. Neither uses the long counts H. -/
def Large (a R α : ℝ) (K : ℕ) : Prop :=
  log a ≤ α / 2 * √R ∧ ∀ x : ℝ, R ≤ x →
    exp (-(α / 16 * √x)) * (x * a ^ (K+3)) ^ 2 ≤ 1

variable {a R α : ℝ} {H : ℕ → ℝ} {L : ℕ → ℕ} {K M s t l : ℕ}

theorem eventually_large (a : ℝ) (hα : 0 < α) (K : ℕ) :
    ∀ᶠ R : ℝ in atTop, Large a R α K := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (Real.tendsto_sqrt_atTop.const_mul_atTop (show 0 < α / 16 by positivity))
  have hm := ht.const_mul ((a ^ (K+3)) ^ 2 / (α / 16) ^ 4)
  rw [mul_zero] at hm
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hm.eventually_le_const zero_lt_one)
  filter_upwards [(Real.tendsto_sqrt_atTop.const_mul_atTop
    (show 0 < α / 2 by positivity)).eventually (eventually_ge_atTop (log a)),
    eventually_ge_atTop B, eventually_ge_atTop 0] with R ha hR hR0
  refine ⟨ha, fun x hx => ?_⟩
  have h := hB x (hR.trans hx)
  simp only [Function.comp_apply] at h
  have he : (√x)^4 = x^2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hR0.trans hx)]
  rw [mul_pow, he] at h
  apply le_trans _ h
  apply le_of_eq
  field_simp

theorem delta_pos (a R α : ℝ) (K M : ℕ) : 0 < delta a R α K M := Real.exp_pos _

theorem fade_le_one (hα : 0 < α) (N s : ℕ) : fade α N s ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
    (Nat.cast_nonneg _))

theorem fade_eq_one {N s : ℕ} (hs : N ≤ s) (α : ℝ) : fade α N s = 1 := by
  simp [fade, Nat.sub_eq_zero_of_le hs]

theorem fade_mono (hα : 0 < α) (N : ℕ) : Monotone (fade α N) := by
  intro s t hst
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Nat.cast_le.mpr (Nat.sub_le_sub_left hst N)) (neg_nonpos.mpr hα.le))

theorem fade_step (hα : 0 < α) (N s : ℕ) :
    fade α N (s+1) ≤ exp α * fade α N s := by
  rw [fade, fade, ← exp_add, exp_le_exp]
  have h : ((N - s : ℕ) : ℝ) ≤ ((N - (s+1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show N-s ≤ N-(s+1)+1 by omega)
  linarith only [mul_le_mul_of_nonneg_left h hα.le]

namespace Waits

theorem delta_square (h : Waits a R H) (hL : Large a R α K) (M : ℕ) :
    delta a R α K M ≤ varrho a R (M/4+1) ^ 2 := by
  let q := M/4 - (K+2)
  have hf : frequency a R (M/4+1) ≤ frequency a R q * a ^ (K+3) := by
    rw [frequency, frequency, mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.growth.le (by unfold q; omega)) h.R_pos.le
  have hh := hL.2 (frequency a R q) (h.frequency_ge q)
  rw [varrho, inv_pow, ← one_div, le_div_iff₀ (pow_pos (h.frequency_pos _) _)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.frequency_pos _).le hf 2)
    (delta_pos _ _ _ _ _).le).trans hh

/-- A label outside the old group has its fourth root absorbed by δ_M. -/
theorem recent (h : Waits a R H) (hα : 0 < α) (hl : M/4 ≤ l+K+2) :
    eps a R α l ^ ((1:ℝ) / 4) ≤ delta a R α K M := by
  rw [eps, delta, ← Real.exp_mul, exp_le_exp]
  have hs := h.short_mono (show M/4 - (K+2) ≤ l by omega)
  linarith only [mul_le_mul_of_nonneg_left hs hα.le]

end Waits

namespace Clock

theorem tail_pos (h : Clock a R H L) (α : ℝ) (M s : ℕ) : 0 < tail a R α L M s :=
  mul_pos (h.waits.varrho_pos _) (exp_pos _)

theorem delta_le (h : Clock a R H L) (α : ℝ) (K M s : ℕ) :
    delta a R α K M ≤ weight a R α K L M s :=
  le_add_of_nonneg_left (h.tail_pos _ _ _).le

theorem weight_pos (h : Clock a R H L) (α : ℝ) (K M s : ℕ) :
    0 < weight a R α K L M s :=
  (delta_pos _ _ _ _ _).trans_le (h.delta_le _ _ _ _)

theorem tail_le (h : Clock a R H L) (hα : 0 < α) (M s : ℕ) :
    tail a R α L M s ≤ varrho a R (gen L s) :=
  mul_le_of_le_one_right (h.waits.varrho_pos _).le (fade_le_one hα _ _)

theorem weight_le (h : Clock a R H L) (hα : 0 < α) (hL : Large a R α K)
    (hs : s ≤ mark L (M+1)) : weight a R α K L M s ≤ 2 * varrho a R (gen L s) := by
  have hδ := (h.waits.delta_square hL M).trans
    ((show varrho a R (M/4+1) ^ 2 ≤ varrho a R (M/4+1) by
        rw [sq]
        exact mul_le_of_le_one_right (h.waits.varrho_pos _).le (h.waits.varrho_le_one _)).trans
      (h.waits.varrho_anti (h.gen_until hs)))
  rw [weight, two_mul]
  exact add_le_add (h.tail_le hα _ _) hδ

theorem varrho_le_weight (_h : Clock a R H L) (α : ℝ) (K : ℕ) (hs : mark L M ≤ s) :
    varrho a R (gen L s) ≤ weight a R α K L M s := by
  rw [weight, tail, fade_eq_one hs, mul_one]
  exact le_add_of_nonneg_right (delta_pos _ _ _ _ _).le

theorem step_factor (h : Clock a R H L) (s : ℕ) :
    1 ≤ stepFactor a L s ∧
      varrho a R (gen L s) = stepFactor a L s * varrho a R (gen L (s+1)) := by
  unfold stepFactor
  split
  next he => simp [he]
  next he =>
    have hs := h.gen_step s
    rw [show gen L (s+1) = gen L s + 1 by omega]
    exact ⟨h.waits.growth.le, by simpa using h.waits.varrho_shift (gen L s) 1⟩

theorem admissible (h : Clock a R H L) (hα : 0 < α) (K M : ℕ) :
    Admissible a α L (mark L (M+1)) (weight a R α K L M) := by
  refine ⟨fun _ _ => h.weight_pos .., fun s _ => ?_⟩
  obtain ⟨h1, he⟩ := h.step_factor s
  have hc := zero_lt_one.trans_le h1
  have hδ := (delta_pos a R α K M).le
  have h₁ : weight a R α K L M s ≤ stepFactor a L s * weight a R α K L M (s+1) := by
    rw [weight, weight, mul_add, tail, tail, he, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (fade_mono hα _ (Nat.le_succ _)) (h.waits.varrho_pos _).le) hc.le)
      (le_mul_of_one_le_left hδ h1)
  have h₂ : weight a R α K L M (s+1) ≤ exp α * weight a R α K L M s := by
    rw [weight, weight, mul_add, tail, tail, mul_left_comm (exp α)]
    exact add_le_add (mul_le_mul (h.waits.varrho_anti (h.gen_step s).1)
      (fade_step hα _ _) (exp_pos _).le (h.waits.varrho_pos _).le)
      (le_mul_of_one_le_left hδ (one_le_exp_iff.mpr hα.le))
  constructor
  · refine le_trans (mul_le_of_le_one_right (inv_pos.mpr hc).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr hα.le))) ?_
    rw [le_div_iff₀ (h.weight_pos ..), inv_mul_le_iff₀ hc]
    exact h₁
  · exact ((div_le_iff₀ (h.weight_pos ..)).mpr h₂).trans
      (le_mul_of_one_le_left (exp_pos _).le h1)

theorem tail_compare (h : Clock a R H L) (hα : 0 < α) (M : ℕ) (hst : s ≤ t) :
    tail a R α L M s ≤ a ^ (gen L t - gen L s) * tail a R α L M t := by
  have he := h.waits.varrho_shift (gen L s) (gen L t - gen L s)
  rw [Nat.add_sub_of_le (h.gen_mono hst)] at he
  rw [tail, tail, he, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (fade_mono hα _ hst) (h.waits.varrho_pos _).le)
    (pow_nonneg h.waits.a_pos.le _)

theorem compare (h : Clock a R H L) (hα : 0 < α) (K M : ℕ) (hst : s ≤ t) :
    weight a R α K L M s ≤ a ^ (gen L t - gen L s) * weight a R α K L M t := by
  rw [weight, weight, mul_add]
  exact add_le_add (h.tail_compare hα M hst)
    (le_mul_of_one_le_left (delta_pos _ _ _ _ _).le (one_le_pow₀ h.waits.growth.le))

/-- The frequency change consumes at most half the exponential rate, up to
one generation factor. -/
theorem gen_exp (h : Clock a R H L) (hα : 0 < α) (hL : Large a R α K) (hst : s ≤ t) :
    ((gen L t : ℝ) - gen L s) * log a ≤ log a + α / 2 * ((t : ℝ) - s) := by
  have hd : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr (Nat.cast_le.mpr hst)
  by_cases hg : (gen L t : ℝ) - gen L s ≤ 1
  · exact (mul_le_of_le_one_left (log_nonneg h.waits.growth.le) hg).trans
      (le_add_of_nonneg_right (mul_nonneg (half_pos hα).le hd))
  have hm := mul_le_mul_of_nonneg_left hL.1 (sub_nonneg.mpr (le_of_not_ge hg))
  have hb := mul_le_mul_of_nonneg_left (h.gap hst) (half_pos hα).le
  linarith only [hm, hb]

theorem tail_damped (h : Clock a R H L) (hα : 0 < α) (hL : Large a R α K)
    (hst : s ≤ t) (ht : t ≤ mark L M) :
    tail a R α L M s ≤ a * exp (-α / 2) ^ (t-s) * tail a R α L M t := by
  have ha := h.waits.a_pos
  have he := h.waits.varrho_shift (gen L s) (gen L t - gen L s)
  rw [Nat.add_sub_of_le (h.gen_mono hst)] at he
  rw [tail, tail, he, mul_assoc, mul_left_comm _ (varrho a R (gen L t)),
    mul_left_comm _ (varrho a R (gen L t))]
  apply mul_le_mul_of_nonneg_left _ (h.waits.varrho_pos _).le
  rw [fade, fade, ← exp_natCast_mul, ← exp_log ha, ← exp_natCast_mul, ← exp_add,
    ← exp_add, ← exp_add, exp_le_exp, Nat.cast_sub (h.gen_mono hst),
    Nat.cast_sub (hst.trans ht), Nat.cast_sub ht, Nat.cast_sub hst]
  linarith only [h.gen_exp hα hL hst]

/-- Uniform comparison through one extension, including the final middle. -/
theorem local_compare (h : Clock a R H L) (hα : 0 < α) (hL : Large a R α K)
    (hst : s ≤ t) (ht : t ≤ mark L (M+1)) :
    weight a R α K L M s ≤ a ^ 2 * weight a R α K L M t := by
  let u := min t (mark L M)
  have huv : u ≤ t := min_le_left _ _
  have hgu : gen L t ≤ gen L u + 1 := by
    by_cases hx : t ≤ mark L M
    · simp [u, min_eq_left hx]
    · rw [show u = mark L M from min_eq_right (le_of_not_ge hx), h.gen_mark]
      exact h.gen_until ht
  have hpost {i : ℕ} (hi : u ≤ i) (hit : i ≤ t) :
      weight a R α K L M i ≤ a * weight a R α K L M t := by
    apply (h.compare hα K M hit).trans
    apply mul_le_mul_of_nonneg_right _ (h.weight_pos ..).le
    have hgi := h.gen_mono hi
    simpa only [pow_one] using pow_le_pow_right₀ h.waits.growth.le
      (show gen L t - gen L i ≤ 1 by omega)
  by_cases hu : s ≤ u
  · have hpre : weight a R α K L M s ≤ a * weight a R α K L M u := by
      rw [weight, weight, mul_add]
      apply add_le_add _ (le_mul_of_one_le_left (delta_pos ..).le h.waits.growth.le)
      refine (h.tail_damped hα hL hu (min_le_right _ _)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.waits.a_pos.le
        (pow_le_one₀ (exp_pos (-α / 2)).le (exp_le_one_iff.mpr (by linarith))))
        (h.tail_pos ..).le
    rw [sq, mul_assoc]
    exact hpre.trans (mul_le_mul_of_nonneg_left (hpost le_rfl huv) h.waits.a_pos.le)
  · apply (hpost (le_of_not_ge hu) hst).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.waits.growth]) (h.weight_pos ..).le

/-- Convolution over old nodes. Its coefficient tends to zero with (W2). -/
theorem history (h : Clock a R H L) (hα : 0 < α) (hL : Large a R α K)
    (hs : s ≤ mark L (M+1)) :
    ∑ t ∈ range s, varrho a R (gen L t) * weight a R α K L M t ≤
      24 * total a R H * (a ^ 2 * weight a R α K L M s) := by
  calc
    _ ≤ ∑ t ∈ range s, varrho a R (gen L t) * (a ^ 2 * weight a R α K L M s) :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
        (h.local_compare hα hL (mem_range.mp ht).le hs) (h.waits.varrho_pos _).le
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h.sum_varrho s)
        (mul_nonneg (sq_nonneg _) (h.weight_pos ..).le)

/-- Old bands lie entirely in the part controlled by the floor. -/
theorem old (h : Clock a R H L) (hα : 0 < α) (hl : l+K+3 ≤ M/4)
    (hs : s ≤ mark L (4*(l+K+1))) :
    weight a R α K L M s ≤ 2 * delta a R α K M := by
  rw [weight, two_mul]
  refine add_le_add ?_ le_rfl
  rw [tail]
  refine le_trans (mul_le_of_le_one_left
    (show 0 ≤ fade α (mark L M) s from (exp_pos _).le)
    (h.waits.varrho_le_one _)) ?_
  rw [fade, delta, exp_le_exp]
  have hb := h.old_distance hl hs
  have ho : 0 ≤ short a R (M/4-(K+2)) := sqrt_nonneg _
  linarith only [mul_le_mul_of_nonneg_left hb hα.le, mul_nonneg hα.le ho]

end Clock
end Kirchhoff.Weights.StageWeight

