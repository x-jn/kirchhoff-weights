module

public import Damping.LocalLinear
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

/-!
# Choosing a common local time

All constants depend only on the constitutive law, a positive coercivity
bound and the upper bound B on the differentiated initial graph density.
No bound on the unweighted displacement is used to choose the lifespan.
-/

noncomputable section
open Set
open scoped NNReal

namespace Damping.Local

/-- Uniform choice for all the coefficient maps at a given size of data. -/
theorem local_parameters {m : ℝ → ℝ} {μ B : ℝ}
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hB : 1 ≤ B) :
    ∃ (K : ℝ) (L k : ℝ≥0) (r δ : ℝ),
      1 ≤ K ∧ 1 ≤ K * μ ∧ Real.exp 2 ≤ K ∧
      (∀ x ∈ Icc 0 B, m x ≤ K) ∧ LipschitzOnWith L m (Icc 0 (K ^ 3 * B)) ∧
      (k : ℝ) = 2 * L * K ^ 3 * B ∧ 0 ≤ r ∧ 4 * L * K ^ 4 * r * B ≤ 1 ∧
      0 < δ ∧ δ ≤ r ^ 2 ∧ δ ≤ 1 ∧ (k : ℝ) / μ * δ ≤ 1 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hm.continuousOn.mono (show Icc 0 B ⊆ Ici 0 from Icc_subset_Ici_self))
  let K := max (max 1 μ⁻¹) (max (Real.exp 2) M)
  have h1 : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : 1 ≤ K * μ := by
    have h : μ⁻¹ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [← div_le_iff₀ hμ, one_div]
    exact h
  have h3 : Real.exp 2 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : ∀ x ∈ Icc 0 B, m x ≤ K := by
    intro x hx
    have h := hM x hx
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_trans (le_max_right _ _) (le_max_right _ _)))
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := Icc 0 (K ^ 3 * B)) isCompact_Icc (hm.mono Icc_subset_Ici_self)
  have hk := zero_le_one.trans h1
  have hb := zero_le_one.trans hB
  let k : ℝ≥0 := ⟨2 * L * K ^ 3 * B, by positivity⟩
  let C := 4 * (L : ℝ) * K ^ 4 * B
  have hC : 0 ≤ C := by unfold C; positivity
  let r := 1 / (1 + C)
  have hr : 0 < r := by unfold r; positivity
  have hsmall (x : ℝ) (hx : 0 ≤ x) : x * (1 / (1 + x)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left zero_le_one
  have hbudget : 4 * L * K ^ 4 * r * B ≤ 1 := by
    rw [mul_right_comm]
    exact hsmall C hC
  let δ := min (min 1 (1 / (1 + (k : ℝ) / μ))) (r ^ 2)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨K, L, k, r, δ, h1, h2, h3, h4, hL, rfl, hr.le, hbudget, hδ,
    min_le_right _ _, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  have hkm := div_nonneg k.2 hμ.le
  exact (mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans (min_le_right _ _)) hkm).trans (hsmall _ hkm)

end Damping.Local
