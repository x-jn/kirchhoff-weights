module

public import Damping.OsgoodRunning
public import Mathlib.MeasureTheory.Measure.Stieltjes

@[expose] public section

/-!
# Stieltjes and lower sum formulations of the Osgood hypothesis

The running maximum always doubles by at most a factor of two. Right
endpoint sums over dyadic shells therefore suffice even for an integrator
having arbitrarily long constant intervals.
-/

open Set MeasureTheory Filter

namespace Damping.Osgood

noncomputable section

variable {n W : ℝ → ℝ} {a b : ℝ}

/-- Extend the high-frequency weight constantly below one. -/
def highWeight (hW : MonotoneOn W (Ici 1)) (hc : ContinuousOn W (Ici 1)) :
    StieltjesFunction ℝ where
  toFun := fun t => W (max 1 t)
  mono' := fun x y h => hW (mem_Ici.mpr (le_max_left 1 x)) (mem_Ici.mpr (le_max_left 1 y))
    (max_le_max_left 1 h)
  right_continuous' := fun _ =>
    (hc.comp_continuous (continuous_const.max continuous_id)
      (fun x => mem_Ici.mpr (le_max_left (1 : ℝ) x))).continuousWithinAt

theorem highWeight_apply (hW : MonotoneOn W (Ici 1)) (hc : ContinuousOn W (Ici 1))
    (ha : 1 ≤ a) : highWeight hW hc a = W a := by
  change W (max 1 a) = W a
  rw [max_eq_right ha]

variable (F : StieltjesFunction ℝ)

private theorem integral_const_Ioc (hab : a ≤ b) (u : ℝ) :
    (∫ _ in Ioc a b, 1 / u ∂F.measure) = (F b - F a) / u := by
  rw [setIntegral_const, measureReal_def, F.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono hab)), smul_eq_mul, mul_one_div]

private theorem inv_intervalIntegrable (hn : MonotoneOn n (Ici 1)) (hn₁ : 0 < n 1)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => 1 / n x) F.measure a b := by
  refine AntitoneOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  intro x hx y hy hxy
  have h1x := ha.trans hx.1
  exact one_div_le_one_div_of_le
    (hn₁.trans_le (hn (mem_Ici.mpr le_rfl) h1x h1x))
    (hn h1x (ha.trans hy.1) hxy)

/-- Every finite lower sum is bounded by the integral when the latter is finite. -/
theorem not_integrable_of_diverges (hn : MonotoneOn n (Ici 1)) (hn₁ : 0 < n 1)
    (hdiv : Diverges F n) :
    ¬ IntegrableOn (fun x => 1 / n x) (Ioi 1) F.measure := by
  intro hi
  obtain ⟨p, N, hp₀, hp, hsum⟩ := hdiv (∫ x in Ioi 1, 1 / n x ∂F.measure)
  have hp₁ : ∀ k, 1 ≤ p k := fun k => hp₀ ▸ hp (Nat.zero_le k)
  have hstep : ∀ k, p k ≤ p (k+1) := fun k => hp (Nat.le_succ k)
  have hint := fun k => inv_intervalIntegrable F hn hn₁ (hp₁ k) (hstep k)
  apply hsum.not_ge
  calc
    _ ≤ ∑ i ∈ Finset.range N, ∫ x in p i..p (i+1), 1 / n x ∂F.measure := by
      apply Finset.sum_le_sum
      intro i _
      rw [← integral_const_Ioc F (hstep i), intervalIntegral.integral_of_le (hstep i)]
      apply setIntegral_mono_on (integrableOn_const) (hint i).1 measurableSet_Ioc
      intro x hx
      have h1x := (hp₁ i).trans hx.1.le
      exact one_div_le_one_div_of_le (hn₁.trans_le (hn (mem_Ici.mpr le_rfl) h1x h1x))
        (hn h1x (hp₁ _) hx.2)
    _ ≤ _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hint k), hp₀,
        intervalIntegral.integral_of_le (hp₁ N)]
      refine setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall fun _ hx => hx.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h1x : 1 ≤ x := le_of_lt hx
      exact (one_div_pos.mpr (hn₁.trans_le (hn (mem_Ici.mpr le_rfl) h1x h1x))).le

/-- Every point above one is in a dyadic shell, including exact powers of two. -/
private theorem cover_dyadic : Ioi (1 : ℝ) ⊆ ⋃ i : ℕ, Ioc (2^i) (2^(i+1)) := by
  intro x hx
  have h : ∃ i : ℕ, x ≤ (2 : ℝ)^i :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (eventually_ge_atTop x)).exists
  have hi := Nat.find_spec h
  have hmin : ∀ k < Nat.find h, ¬ x ≤ (2 : ℝ)^k := fun _ hlt => Nat.find_min h hlt
  generalize Nat.find h = i at hi hmin
  cases i with
  | zero => exact ((show 1 < x from hx).not_ge (by simpa using hi)).elim
  | succ i =>
    exact mem_iUnion.mpr ⟨i, lt_of_not_ge (hmin i (Nat.lt_succ_self i)), hi⟩

/-- Summable dyadic lower sums suffice for integrability when `n` doubles. -/
theorem integrable_of_summable_dyadic (hn : MonotoneOn n (Ici 1)) (hn₁ : 0 < n 1)
    (hd : ∀ x ≥ 1, n (2*x) ≤ 2*n x)
    (hs : Summable (fun i : ℕ => (F (2^(i+1)) - F (2^i)) / n (2^(i+1)))) :
    IntegrableOn (fun x => 1 / n x) (Ioi 1) F.measure := by
  have hpow : ∀ i : ℕ, 1 ≤ (2 : ℝ)^i := fun _ => one_le_pow₀ one_le_two
  have hstep : ∀ i : ℕ, (2 : ℝ)^i ≤ 2^(i+1) :=
    fun i => pow_le_pow_right₀ one_le_two (Nat.le_succ i)
  have hpos : ∀ x ≥ 1, 0 < n x := fun _ hx =>
    hn₁.trans_le (hn (mem_Ici.mpr le_rfl) hx hx)
  have hi := fun i => (inv_intervalIntegrable F hn hn₁ (hpow i) (hstep i)).1
  refine IntegrableOn.mono_set (integrableOn_iUnion_of_summable_integral_norm hi ?_) cover_dyadic
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _)) ?_
    (hs.mul_left 2)
  intro i
  calc
    _ ≤ ∫ _ in Ioc ((2 : ℝ)^i) (2^(i+1)), 1 / n (2^i) ∂F.measure := by
      apply setIntegral_mono_on ((hi i).norm) (integrableOn_const) measurableSet_Ioc
      intro x hx
      have h1x := (hpow i).trans hx.1.le
      rw [Real.norm_of_nonneg (one_div_pos.mpr (hpos _ h1x)).le]
      exact one_div_le_one_div_of_le (hpos _ (hpow i)) (hn (hpow i) h1x hx.1.le)
    _ ≤ _ := by
      rw [integral_const_Ioc F (hstep i), ← mul_div_assoc,
        div_le_div_iff₀ (hpos _ (hpow i)) (hpos _ (hpow (i+1))), mul_comm (2 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by rw [pow_succ']; exact hd _ (hpow i))
        (sub_nonneg.mpr (F.mono (hstep i)))

theorem diverges_iff_not_integrable (hn : MonotoneOn n (Ici 1)) (hn₁ : 0 < n 1)
    (hd : ∀ x ≥ 1, n (2*x) ≤ 2*n x) :
    Diverges F n ↔ ¬ IntegrableOn (fun x => 1 / n x) (Ioi 1) F.measure := by
  refine ⟨not_integrable_of_diverges F hn hn₁, fun h => ?_⟩
  exact diverges_of_dyadic (F.mono.monotoneOn _)
    (fun _ hx => hn₁.trans_le (hn (mem_Ici.mpr le_rfl) hx hx))
    (fun hs => h (integrable_of_summable_dyadic F hn hn₁ hd hs))

theorem diverges_congr {U : ℝ → ℝ} (h : EqOn W U (Ici 1)) :
    Diverges W n ↔ Diverges U n := by
  have go {W U : ℝ → ℝ} (he : EqOn W U (Ici 1)) (hdiv : Diverges W n) :
      Diverges U n := by
    intro B
    obtain ⟨p, N, hp₀, hp, hsum⟩ := hdiv B
    have hp₁ : ∀ k, 1 ≤ p k := fun k => hp₀ ▸ hp (Nat.zero_le k)
    refine ⟨p, N, hp₀, hp, hsum.trans_le ?_⟩
    apply Finset.sum_le_sum
    intro i _
    rw [he (hp₁ (i+1)), he (hp₁ i)]
  exact ⟨go h, go h.symm⟩

/-- Exact equivalence for the running maximum of Theorem 2.1. -/
theorem diverges_iff_stieltjes {γ : ℝ → ℝ} (hγ : ∀ t ≥ 1, 0 ≤ γ t)
    (hm : MonotoneOn γ (Ici 1)) (hW : MonotoneOn W (Ici 1)) (hc : ContinuousOn W (Ici 1)) :
    Diverges W (running γ) ↔
      ¬ IntegrableOn (fun x => 1 / running γ x) (Ioi 1) (highWeight hW hc).measure := by
  rw [← diverges_iff_not_integrable (highWeight hW hc) (running_mono hγ)
    (running_pos hγ le_rfl) (fun _ hx => running_double hγ hm hx)]
  exact diverges_congr (fun _ hx => (highWeight_apply hW hc hx).symm)

end

end Damping.Osgood
