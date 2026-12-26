module

public import Weights.WaitClusters

@[expose] public section

/-!
# From the cluster amplitudes at time zero to the spectral measure

The amplitudes are constant across each cluster. A finite-dimensional
low-frequency contribution can be included as any finite measure of
bounded support. The remaining measures need only be probability measures
on the indicated intervals, with no assumption on their atoms.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Real MeasureTheory Filter
open scoped ENNReal

variable {φ : ℝ → ℝ} {a R μ C D B Θ q : ℝ} {k : ℕ}

theorem weighted_compact_integral (hw : IsWeight φ) {η : Measure ℝ}
    (hη : η univ ≠ ∞) (hB : 1 ≤ B) (hbound : ∀ᵐ x ∂η, x ∈ Icc 1 B)
    (hΘ : 0 < Θ) (hq : 0 < q) :
    (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (Θ * φ x) * x ^ q) ∂η) < ∞ := by
  refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_
  have h : (∫⁻ _ : ℝ, ENNReal.ofReal (exp (Θ * φ B) * B ^ q) ∂η) < ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hη)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h
  filter_upwards [hbound] with x hx
  exact ENNReal.ofReal_le_ofReal (mul_le_mul
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw.2 hx.1 hB hx.2) hΘ.le))
    (rpow_le_rpow (zero_le_one.trans hx.1) hx.2 hq.le)
    (rpow_nonneg (zero_le_one.trans hx.1) q) (exp_pos _).le)

/-- One family of normalized cluster measures, weighted by the squared
initial amplitude on each cluster. -/
theorem weighted_prepared_integral (hw : IsWeight φ) (hf : FiniteWeight φ)
    (ha : 1 < a) (hR : 1 ≤ R) {ν : ℕ → Measure ℝ} {z : ℕ → ℝ}
    (hν : ∀ j, ν j univ = 1) (hsupp : ∀ j, ∀ᵐ x ∂ν j, x ∈ Icc 1 (scale R a (j+k)))
    (hC : 0 ≤ C) (hμ : 0 < μ)
    (htail : ∀ᶠ j in atTop, |z j| ≤ D * exp (-μ * wait φ a k R j))
    (hΘ : 0 < Θ) (hq : 0 < q) :
    (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (Θ * φ x) * x ^ q)
      ∂Measure.sum (fun j => ENNReal.ofReal (C * z j ^ 2) • ν j)) < ∞ := by
  have he (j : ℕ) :
      (ENNReal.ofReal (C * z j ^ 2) • ν j) univ = ENNReal.ofReal (C * z j ^ 2) := by
    rw [smul_apply, hν, smul_eq_mul, mul_one]
  refine weighted_cluster_integral (k := k) hw hf ha hR
    (fun j => (he j).trans_ne ENNReal.ofReal_ne_top)
    (fun j => Measure.ae_smul_measure (hsupp j) _)
    (show 0 ≤ C * D ^ 2 by positivity) (show 0 < 2 * μ by positivity) ?_ hΘ hq
  filter_upwards [htail] with j hj
  simp only [Measure.real, he, ENNReal.toReal_ofReal (by positivity : 0 ≤ C * z j ^ 2)]
  calc
    _ ≤ C * (D * exp (-μ * wait φ a k R j)) ^ 2 :=
      mul_le_mul_of_nonneg_left ((sq_abs _).symm.le.trans
        (pow_le_pow_left₀ (abs_nonneg _) hj 2)) hC
    _ = _ := by
      rw [mul_pow, sq (exp _), ← exp_add]
      ring_nf

/-- The actual data measure may be dominated by a low-frequency remainder
and a sum of cluster contributions with finitely many types in each
generation. -/
theorem weighted_spectral_data (hw : IsWeight φ) (hf : FiniteWeight φ)
    (ha : 1 < a) (hR : 1 ≤ R) {ι : Type*} [Fintype ι]
    {ρ η : Measure ℝ} {ν : ι → ℕ → Measure ℝ} {z : ι → ℕ → ℝ}
    (hη : η univ ≠ ∞) (hB : 1 ≤ B) (hbound : ∀ᵐ x ∂η, x ∈ Icc 1 B)
    (hν : ∀ i j, ν i j univ = 1)
    (hsupp : ∀ i j, ∀ᵐ x ∂ν i j, x ∈ Icc 1 (scale R a (j+k)))
    (hC : 0 ≤ C) (hμ : 0 < μ)
    (htail : ∀ i, ∀ᶠ j in atTop, |z i j| ≤ D * exp (-μ * wait φ a k R j))
    (hρ : ρ ≤ η + Measure.sum (fun i =>
        Measure.sum (fun j => ENNReal.ofReal (C * z i j ^ 2) • ν i j)))
    (hΘ : 0 < Θ) (hq : 0 < q) :
    (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (Θ * φ x) * x ^ q) ∂ρ) < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono (Subset.refl _) hρ) le_rfl) ?_
  rw [Measure.restrict_add, lintegral_add_measure, ENNReal.add_lt_top]
  refine ⟨weighted_compact_integral hw hη hB hbound hΘ hq, ?_⟩
  rw [Measure.restrict_sum _ measurableSet_Ici, lintegral_sum_measure,
    tsum_fintype, ENNReal.sum_lt_top]
  exact fun i _ => weighted_prepared_integral hw hf ha hR (hν i) (hsupp i)
    hC hμ (htail i) hΘ hq

/-- A pointwise local measure comparison yields the global domination
used above. Overlapping supports are permitted here. -/
theorem measure_le_cluster_sum {ι : Type*} [Fintype ι] {ρ : Measure ℝ}
    {S : ι → ℕ → Set ℝ} {ν : ι → ℕ → Measure ℝ}
    (hcover : ∀ᵐ x ∂ρ, x ∈ Icc 1 B ∪ ⋃ i, ⋃ j, S i j)
    (hlocal : ∀ i j, ρ.restrict (S i j) ≤ ν i j) :
    ρ ≤ ρ.restrict (Icc 1 B) + Measure.sum (fun i => Measure.sum (ν i)) := by
  refine le_trans (Measure.restrict_eq_self_of_ae_mem hcover).ge
    ((Measure.restrict_union_le _ _).trans (add_le_add le_rfl ?_))
  refine Measure.restrict_iUnion_le.trans ?_
  apply Measure.le_iff.mpr
  intro t ht
  rw [Measure.sum_apply _ ht, Measure.sum_apply _ ht]
  refine tsum_le_tsum fun i => ?_
  refine le_trans (Measure.restrict_iUnion_le (μ := ρ) (s := S i) t) ?_
  rw [Measure.sum_apply _ ht, Measure.sum_apply _ ht]
  exact tsum_le_tsum fun j => hlocal i j t

theorem weighted_spectral_data_of_local (hw : IsWeight φ) (hf : FiniteWeight φ)
    (ha : 1 < a) (hR : 1 ≤ R) {ι : Type*} [Fintype ι]
    {ρ : Measure ℝ} {S : ι → ℕ → Set ℝ} {ν : ι → ℕ → Measure ℝ} {z : ι → ℕ → ℝ}
    (hB : 1 ≤ B) (hfin : ρ (Icc 1 B) ≠ ∞)
    (hν : ∀ i j, ν i j univ = 1)
    (hsupp : ∀ i j, ∀ᵐ x ∂ν i j, x ∈ Icc 1 (scale R a (j+k)))
    (hC : 0 ≤ C) (hμ : 0 < μ)
    (htail : ∀ i, ∀ᶠ j in atTop, |z i j| ≤ D * exp (-μ * wait φ a k R j))
    (hcover : ∀ᵐ x ∂ρ, x ∈ Icc 1 B ∪ ⋃ i, ⋃ j, S i j)
    (hlocal : ∀ i j, ρ.restrict (S i j) ≤ ENNReal.ofReal (C * z i j ^ 2) • ν i j)
    (hΘ : 0 < Θ) (hq : 0 < q) :
    (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (Θ * φ x) * x ^ q) ∂ρ) < ∞ := by
  have hm := measure_le_cluster_sum (ν := fun i j => ENNReal.ofReal (C * z i j ^ 2) • ν i j)
    hcover hlocal
  exact weighted_spectral_data hw hf ha hR
    ((Measure.restrict_apply_univ _).trans_ne hfin) hB (ae_restrict_mem measurableSet_Icc)
    hν hsupp hC hμ htail hm hΘ hq

end Kirchhoff.Weights
