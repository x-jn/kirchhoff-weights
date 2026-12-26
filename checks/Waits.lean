module

import Solution

noncomputable section
namespace Kirchhoff.Weights
open Filter Set Real MeasureTheory Examples
open scoped Topology ENNReal

example : FiniteWeight (fun _ => 0) := zero_weight.2
example (H : ℝ) (hH : 0 ≤ H) : FiniteWeight (step 7 H) := (step_weight 7 hH).2
example : FiniteWeight (logPower 2) := (finite_logPower_iff _).mpr (by norm_num)
example : ¬ FiniteWeight (logPower 1) := by rw [finite_logPower_iff]; norm_num
example : FiniteWeight (iterLogPower (3/2)) := (finite_iterLogPower_iff _).mpr (by norm_num)
example : ¬ FiniteWeight (iterLogPower 1) := by rw [finite_iterLogPower_iff]; norm_num

example {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) (hb1 : ∀ j, 1 ≤ b j) :
    ¬ FiniteWeight (stair b b) := by
  rw [finite_stair_iff hb hb1 (fun j => zero_le_one.trans (hb1 j))]
  have h (j : ℕ) : b j / b j = 1 := div_self (zero_lt_one.trans_le (hb1 j)).ne'
  simp only [h, summable_const_iff, one_ne_zero, not_false_eq_true]

example (K : ℝ) :
    ∀ᶠ R in atTop, ∀ j, K ≤ wait (fun _ => 0) 2 3 R j ^ 2 / scale R 2 j :=
  wait_quadratic_diverges zero_weight.1 zero_weight.2 (by norm_num) _ K

example (a R : ℝ) (ha : 1 < a) (hR : 1 ≤ R) (k : ℕ) :
    Summable (fun j => wait jumps a k R j / scale R a j) ∧
    ∀ C : ℝ, ∃ j, C * wait jumps a k R j < wait jumps a k R (j+1) :=
  ⟨(wait_cost jumps_weight.1.1 jumps_weight.1.2 jumps_weight.2 ha k hR).1,
    wait_jumps_unbounded ha hR k⟩

example (R : ℝ) (hR : 1 ≤ R) :
    ¬ Summable (fun j => iterLogPower 1 (scale R 2 j) / scale R 2 j) := by
  rw [← finiteWeight_iff_sampling (iterLogPower_weight 1) hR (by norm_num : (1:ℝ) < 2),
    finite_iterLogPower_iff]
  norm_num

example : ∃ k : ℕ, 1 ≤ k ∧
    Tendsto (fun R => StageWeight.budget 2 R (wait jumps 2 k R)) atTop (𝓝 0) ∧
    ∀ᶠ R in atTop, ∀ (j : ℕ) (x : ℝ), 1 ≤ x → x ≤ 7 * scale R 2 (j+1) →
      jumps x ≤ sqrt (tail (augmented jumps) (scale R 2 (j+1))) * wait jumps 2 k R j := by
  obtain ⟨k,hk,hb,_,hr⟩ := schedule_for_clusters jumps_weight.1 jumps_weight.2
    (by norm_num : (1:ℝ) < 2) 7
  exact ⟨k,hk,hb,hr.mono fun _ h j x hx hu => (h.2.2 j x hx hu).2⟩

example {f g : ℝ → ℝ} {a R C μ : ℝ} {k : ℕ} (hμ : 0 < μ)
    (h : ∀ᶠ n in atTop, (coeff f n = 0 ∧ coeff g n = 0) ∨
      ∃ j, freq n ≤ scale R a (j+k) ∧
        |coeff f n| + |coeff g n| ≤ C * exp (-μ * wait jumps a k R j)) :
    AllData jumps f g :=
  allData_of_prepared jumps_weight.1 jumps_weight.2 hμ h

example {a R C μ : ℝ} {k : ℕ} (ha : 1 < a) (hR : 1 ≤ R) {ν : ℕ → Measure ℝ}
    (hfin : ∀ j, ν j univ ≠ ∞)
    (hsupp : ∀ j, ∀ᵐ x ∂ν j, x ∈ Icc 1 (scale R a (j+k)))
    (hC : 0 ≤ C) (hμ : 0 < μ)
    (htail : ∀ᶠ j in atTop, (ν j).real univ ≤ C * exp (-μ * wait jumps a k R j)) :
    ∀ Θ q : ℝ, 0 < Θ → 0 < q →
      (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (Θ * jumps x) * x ^ q) ∂Measure.sum ν) < ∞ :=
  fun _ _ hΘ hq => weighted_cluster_integral jumps_weight.1 jumps_weight.2 ha hR
    hfin hsupp hC hμ htail hΘ hq

example {f g : ℝ → ℝ} (h : AllData (logPower 2) f g) :
    ∀ s r : ℝ, 1 < s → 0 < r →
      Summable (fun n => exp (2 * r * freq n ^ (1/s)) *
        (coeff f n ^ 2 + coeff g n ^ 2)) :=
  fun _ _ hs hr => gevrey_series h hs hr

example {ν : Measure ℝ}
    (hν : (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (logPower 2 x) * x) ∂ν) < ∞) :
    ∀ s r : ℝ, 1 < s → 0 < r →
      (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (2 * r * x ^ (1/s))) ∂ν) < ∞ :=
  fun _ _ hs hr => gevrey_spectral_integral hν hs hr

example {a R C D μ B : ℝ} {k : ℕ} (ha : 1 < a) (hR : 1 ≤ R)
    {ρ : Measure ℝ} {S : Fin 5 → ℕ → Set ℝ} {ν : Fin 5 → ℕ → Measure ℝ}
    {z : Fin 5 → ℕ → ℝ} (hB : 1 ≤ B) (hfin : ρ (Icc 1 B) ≠ ∞)
    (hν : ∀ i j, ν i j univ = 1)
    (hsupp : ∀ i j, ∀ᵐ x ∂ν i j, x ∈ Icc 1 (scale R a (j+k)))
    (hC : 0 ≤ C) (hμ : 0 < μ)
    (htail : ∀ i, ∀ᶠ j in atTop, |z i j| ≤ D * exp (-μ * wait (logPower 2) a k R j))
    (hcover : ∀ᵐ x ∂ρ, x ∈ Icc 1 B ∪ ⋃ i, ⋃ j, S i j)
    (hlocal : ∀ i j, ρ.restrict (S i j) ≤ ENNReal.ofReal (C * z i j ^ 2) • ν i j) :
    ∀ s r : ℝ, 1 < s → 0 < r →
      (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (2 * r * x ^ (1/s))) ∂ρ) < ∞ := by
  have h := weighted_spectral_data_of_local logPower_two.1 logPower_two.2 ha hR
    hB hfin hν hsupp hC hμ htail hcover hlocal one_pos one_pos
  simp only [one_mul, Real.rpow_one] at h
  exact fun _ _ hs hr => gevrey_spectral_integral h hs hr

#print axioms sampling_bound
#print axioms wait_W1
#print axioms wait_cost
#print axioms wait_W2
#print axioms schedule_for_clusters
#print axioms wait_node_budget
#print axioms finiteWeight_iff_sampling
#print axioms finiteWeight_iff_schedule
#print axioms wait_quadratic_diverges
#print axioms allData_of_wait_tail
#print axioms allData_of_prepared
#print axioms weighted_cluster_integral
#print axioms zero_weight
#print axioms step_weight
#print axioms finite_logPower_iff
#print axioms finite_iterLogPower_iff
#print axioms finite_stair_iff
#print axioms jumps_weight
#print axioms wait_jumps_unbounded
#print axioms logPower_two
#print axioms gevrey_le_logPower
#print axioms gevrey_series
#print axioms gevrey_spectral_integral
#print axioms weighted_spectral_data_of_local
end Kirchhoff.Weights
