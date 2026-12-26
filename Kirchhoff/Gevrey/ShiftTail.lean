module

public import Kirchhoff.Gevrey.Shift
public import Kirchhoff.Analysis.Duration
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Time remaining for real power weights

The mean value theorem compares a single generation weight with the
difference of two neighboring powers. Telescoping gives estimates on
the entire closed generation interval, including its endpoints.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Duration (start)
open scoped Topology

variable {L : Shift} {c C t : ℝ} {j : ℕ} {d : ℕ → ℝ}

/-- The antiderivative scale of the physical durations. -/
def powerTail (L : Shift) (j : ℕ) := (L.x + (j:ℝ)) ^ (1 - L.p)

theorem powerTail_pos (hL : 0 < L.x) (j : ℕ) : 0 < powerTail L j := by
  unfold powerTail
  positivity

theorem powerTail_tendsto (L : Shift) : Tendsto (powerTail L) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => L.x + (j:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop L.x tendsto_natCast_atTop_atTop
  change Tendsto (fun j : ℕ => (L.x + (j:ℝ)) ^ (1 - L.p)) atTop (𝓝 0)
  simpa only [neg_sub, Function.comp_def] using
    (tendsto_rpow_neg_atTop (sub_pos.mpr L.hp)).comp h

private theorem shifted_step (hL : 0 < L.x) (j : ℕ) :
    L.x + (↑(j+1) : ℝ) ≤ (1+1/L.x) * (L.x+j) := by
  push_cast
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) j]

private theorem mean_point (hL : 0 < L.x) (j : ℕ) :
    ∃ z ∈ Ioo (L.x+j) (L.x+(↑(j+1):ℝ)),
      powerTail L j - powerTail L (j+1) = (L.p-1) / z^L.p := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => y ^ (1 - L.p)) ((1 - L.p) * x ^ (1 - L.p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h₁ : 0 < L.x + (j:ℝ) := by positivity
  have h₂ : L.x + (↑(j+1):ℝ) - (L.x+j) = 1 := by push_cast; ring
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope (fun x => x ^ (1-L.p))
    (fun x => (1-L.p) * x ^ (1-L.p-1))
    (show L.x+j < L.x+(↑(j+1):ℝ) by linarith only [h₂])
    (fun x hx => (hd x (h₁.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (h₁.trans hx.1))
  rw [h₂, div_one, show 1 - L.p - 1 = -L.p by ring,
    Real.rpow_neg (h₁.trans hz.1).le] at h
  refine ⟨z,hz,?_⟩
  unfold powerTail
  rw [div_eq_mul_inv]
  linarith only [h]

theorem powerTail_step (hL : 0 < L.x) (j : ℕ) :
    (powerTail L j - powerTail L (j+1)) / (L.p-1) ≤ 1 / (L.x+j)^L.p ∧
    1 / (L.x+j)^L.p ≤
      ((1 + 1/L.x)^L.p / (L.p-1)) * (powerTail L j - powerTail L (j+1)) := by
  obtain ⟨z, hz, hm⟩ := mean_point hL j
  have hp := sub_pos.mpr L.hp
  have hx : 0 < L.x + (j:ℝ) := by positivity
  have h₀ := hx.trans hz.1
  have hu := Real.rpow_le_rpow h₀.le (hz.2.le.trans (shifted_step hL j)) L.pos.le
  rw [Real.mul_rpow (by positivity) hx.le] at hu
  rw [hm]
  constructor
  · rw [div_right_comm, div_self hp.ne']
    exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow hx.le hz.1.le L.pos.le)
  · rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hu

theorem powerTail_next (hL : 0 < L.x) (j : ℕ) :
    powerTail L j ≤ (1+1/L.x)^(L.p-1) * powerTail L (j+1) := by
  have hp := sub_pos.mpr L.hp
  have hh := Real.rpow_le_rpow (by positivity) (shifted_step hL j) hp.le
  rw [Real.mul_rpow (by positivity) (by positivity)] at hh
  unfold powerTail
  rw [show 1 - L.p = -(L.p-1) by ring, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hh

/-- The two-sided bound at a join is obtained by comparing monotone
perturbations of the partial sums with their common limit. -/
theorem remaining_start (hL : 0 < L.x) (hc : 0 < c) (hC : 0 < C) (hs : Summable d)
    (hd : ∀ j : ℕ, c / (L.x+j)^L.p ≤ d j ∧ d j ≤ C / (L.x+j)^L.p) (j : ℕ) :
    c/(L.p-1) * powerTail L j ≤ (∑' k, d k) - start d j ∧
    (∑' k, d k) - start d j ≤ C * ((1+1/L.x)^L.p/(L.p-1)) * powerTail L j := by
  have hlim (b : ℝ) : Tendsto (fun n => start d n + b * powerTail L n)
      atTop (𝓝 (∑' k, d k)) := by
    simpa only [mul_zero, add_zero] using
      (Duration.tendsto_start_tsum hs).add ((powerTail_tendsto L).const_mul b)
  have hm : Monotone (fun n => start d n + c/(L.p-1) * powerTail L n) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Duration.start_succ]
    have hv := mul_le_mul_of_nonneg_left (powerTail_step hL n).1 hc.le
    rw [← mul_div_assoc c 1, mul_one] at hv
    have hx := (hd n).1
    simp only [div_eq_mul_inv] at hv hx ⊢
    linarith only [hv, hx]
  have ha : Antitone (fun n => start d n + C * ((1+1/L.x)^L.p/(L.p-1)) * powerTail L n) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [Duration.start_succ]
    have hv := mul_le_mul_of_nonneg_left (powerTail_step hL n).2 hC.le
    rw [← mul_div_assoc, mul_one] at hv
    have hx := (hd n).2
    simp only [div_eq_mul_inv] at hv hx ⊢
    linarith only [hv, hx]
  have hl := ge_of_tendsto (hlim (c/(L.p-1))) ((eventually_ge_atTop j).mono fun _ h => hm h)
  have hu := le_of_tendsto (hlim (C * ((1+1/L.x)^L.p/(L.p-1)))) ((eventually_ge_atTop j).mono fun _ h => ha h)
  constructor <;> linarith only [hl, hu]

theorem remaining (hL : 0 < L.x) (hc : 0 < c) (hC : 0 < C) (hs : Summable d)
    (hd : ∀ j : ℕ, c / (L.x+j)^L.p ≤ d j ∧ d j ≤ C / (L.x+j)^L.p)
    (ht : t ∈ Icc (start d j) (start d (j+1))) :
    c / ((L.p-1) * (1+1/L.x)^(L.p-1)) * powerTail L j ≤ (∑' k, d k) - t ∧
    (∑' k, d k) - t ≤ C * ((1+1/L.x)^L.p/(L.p-1)) * powerTail L j := by
  have hp := sub_pos.mpr L.hp
  have hh := remaining_start hL hc hC hs hd
  constructor
  · apply (mul_le_mul_of_nonneg_left (powerTail_next hL j)
      (by positivity : 0 ≤ c / ((L.p-1) * (1 + 1/L.x)^(L.p-1)))).trans
    rw [show c / ((L.p-1) * (1 + 1/L.x)^(L.p-1)) * ((1 + 1/L.x)^(L.p-1) * powerTail L (j+1)) =
      c/(L.p-1) * powerTail L (j+1) by field_simp]
    exact (hh (j+1)).1.trans (sub_le_sub_left ht.2 _)
  · exact (sub_le_sub_left ht.1 _).trans (hh j).2

#print axioms remaining

end Kirchhoff.Gevrey.Scale
