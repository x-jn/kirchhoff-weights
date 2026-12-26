module

public import Damping.SparseCaps

@[expose] public section

/-!
# Initial moments in the spectral-measure setting

At time zero the scaled pair on a cluster is constant in its spectral
parameter. Undoing the scaling and recovering displacement give the two
densities below. The control is uniform inside each cluster, including
when the spectral measure has no atoms.
-/

open Damping.Waits
open Filter MeasureTheory Set
open scoped ENNReal

namespace Damping.Sparse

/-- The sum of the cluster measures of the two data after undoing the
`β` scaling. The variables `x i`, `v i` refer to the scaled central pair. -/
noncomputable def initialMeasure {ι : Type*} (ν : ι → Measure ℝ) (x v : ι → ℝ)
    (β : ℝ) : Measure ℝ :=
  Measure.sum fun i => (ν i).withDensity fun ω =>
    ENNReal.ofReal ((x i / (Real.sqrt β * ω)) ^ 2 + (v i / β) ^ 2)

/-- Rewriting a weighted moment of the data measure as cluster integrals.
Only values of the weight on `[1,∞)` need to be measurable. -/
theorem initialMeasure_moment {ι : Type*} {φ : ℝ → ℝ} {ν : ι → Measure ℝ}
    (hφ : MonotoneOn φ (Ici 1)) (hν : ∀ i, ∀ᵐ ω ∂ν i, 1 ≤ ω)
    (x v : ι → ℝ) (β Θ q : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (Θ * φ ω) * ω ^ q) ∂initialMeasure ν x v β) =
      ∑' i, ∫⁻ ω, ENNReal.ofReal (Real.exp (Θ * φ ω) * ω ^ q *
        ((x i / (Real.sqrt β * ω)) ^ 2 + (v i / β) ^ 2)) ∂ν i := by
  rw [initialMeasure, lintegral_sum_measure]
  apply tsum_congr
  intro i
  have hm : Monotone (fun ω : ℝ => φ (max ω 1)) :=
    fun x y h => hφ (le_max_right x 1) (le_max_right y 1) (max_le_max h le_rfl)
  have hfm : AEMeasurable φ (ν i) := by
    apply hm.measurable.aemeasurable.congr
    filter_upwards [hν i] with ω hω
    rw [max_eq_left hω]
  have hw : AEMeasurable (fun ω : ℝ => ENNReal.ofReal (Real.exp (Θ * φ ω) * ω ^ q)) (ν i) :=
    ((aemeasurable_const.mul hfm).exp.mul
      (measurable_id.pow_const q).aemeasurable).ennreal_ofReal
  have hd : Measurable (fun ω : ℝ =>
      ENNReal.ofReal ((x i / (Real.sqrt β * ω)) ^ 2 + (v i / β) ^ 2)) := by
    fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul₀ hd.aemeasurable hw]
  apply lintegral_congr
  intro ω
  dsimp only [Pi.mul_apply]
  rw [mul_comm (Real.exp _ * _)]
  exact (ENNReal.ofReal_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm

variable {D : Type*} [Fintype D]
variable {γ φ : ℝ → ℝ} {ν : ℕ × D → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
variable {x v : ℕ × D → ℝ} {R a A μ C β : ℝ} {k : ℕ}

/-- The analogue of (eq:data) for normalized spectral packets, as an
extended integral against the sum of their initial data measures. The
point `(1,F)` and all generation-zero centers need no smallness bound. -/
theorem cluster_data_of_finite (F : D)
    (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ r ≥ 0, 0 ≤ γ r)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ r ≥ 1, 0 ≤ φ r)
    (hfin : IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1))
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ) (hβ : 0 < β)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k - 1))
    (hν : ∀ i : ℕ × D, ∀ᵐ ω ∂ν i, 1 ≤ ω ∧ ω ≤ A * freq R a i.1)
    (hcoeff : ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F) → |x i| + |v i| ≤
      C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (i.1 - 1))) :
    ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (Θ * φ ω) * ω ^ q) ∂initialMeasure ν x v β) < ∞ := by
  intro Θ hΘ q hq
  rw [initialMeasure_moment hφ (fun i => (hν i).mono fun _ h => h.1),
    tsum_prod', tsum_comm, tsum_fintype, ENNReal.sum_lt_top]
  intro d _
  let B : ℕ → ℝ := fun l => (β⁻¹ + (β ^ 2)⁻¹) *
    (Real.exp (Θ * φ (A * freq R a l)) * (A * freq R a l) ^ q *
      (x (l, d) ^ 2 + v (l, d) ^ 2))
  have hB : Summable B := by
    refine (endpoint_summable (x := fun l => x (l,d)) (v := fun l => v (l,d))
      (C := C) hγ hγ0 hφ hφ0 hfin hR ha hA hμ hk hshift ?_ hΘ hq).mul_left _
    intro l hl
    apply hcoeff (l,d) (by change 1 ≤ l; omega)
    intro h
    have he : l = 1 := congrArg Prod.fst h
    omega
  have hB₀ (l : ℕ) : 0 ≤ B l := by
    have hfreq := zero_le_one.trans (one_le_freq hR ha.le l)
    unfold B
    positivity
  have hsum : ∑' l, ENNReal.ofReal (B l) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hB₀ hB]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (tsum_le_tsum ?_) hsum
  intro l
  calc
    _ ≤ ∫⁻ _ω, ENNReal.ofReal (B l) ∂ν (l,d) := by
      apply lintegral_mono_ae
      filter_upwards [hν (l,d)] with ω hω
      exact ENNReal.ofReal_le_ofReal (weighted_cluster_le hφ hβ hω.1 hω.2 hΘ hq _ _)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end Damping.Sparse
