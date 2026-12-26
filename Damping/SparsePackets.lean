module

public import Damping.SparseCriterion
public import Damping.SparseClusters
public import Damping.WaitsCriterion

@[expose] public section

/-!
# One admissible schedule for all packet frequencies

The envelope of the ideal frequencies fixes the cap and shift. The
initial scale can then absorb any fixed center error and a further
displacement within a spectral packet. All moment conclusions are for
the same set of data.
-/

noncomputable section
namespace Damping.Sparse
open Damping.Waits Set Filter MeasureTheory
open scoped Topology ENNReal

variable {γ φ : ℝ → ℝ} {R a A μ C β : ℝ} {k : ℕ}

/-- The envelope is chosen before the waiting times, the initial scale,
or the perturbed spectral centers. It covers the whole packet. -/
theorem common_schedule (hγ : RegularDamping γ) (hφ : Weight φ)
    (hfin : Converges γ φ) (ha : 1 < a) {p P : ℝ} (hp : 0 < p) (hP : 0 ≤ P) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1) ∧
      ∃ k : ℕ, 1 ≤ k ∧ A ≤ a ^ (k - 1) ∧ Admissible γ φ a A θ k ∧
      ∀ C₀ : ℝ, ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧
        ∀ j l : ℕ, l ≤ j + 1 → ∀ Ω σ ω : ℝ, p ≤ Ω → Ω ≤ a ^ l * P →
          |σ - R * Ω| ≤ C₀ → |ω - σ| ≤ 1 → 1 ≤ ω ∧ ω ≤ A * freq R a j := by
  obtain ⟨A,hA,k,hk,hshift,hcap⟩ := common_frequency_cap ha hP
  obtain ⟨t,ht,hreg⟩ := hγ.2.2
  obtain ⟨θ,hθ,hθ',hreg'⟩ := positive_exponent hγ.2.1 ht hreg
  refine ⟨A,hA,θ,hθ,hθ',hreg',k,hk,hshift,
    admissible hγ.1 hγ.2.1 hφ.1 hφ.2 hfin ha hA hk hshift hθ hθ' hreg', ?_⟩
  intro C₀
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (C₀ + 1),
    eventually_ge_atTop ((C₀ + 2) / p)] with R hR hR' hR''
  refine ⟨hR, ?_⟩
  intro j l hl Ω σ ω hΩ hu hσ hω
  have h₁ := ((div_le_iff₀ hp).mp hR'').trans
    (mul_le_mul_of_nonneg_left hΩ (zero_le_one.trans hR))
  have h₂ : |ω - R * Ω| ≤ C₀ + 1 :=
    (abs_sub_le _ σ _).trans ((add_le_add hω hσ).trans_eq (add_comm _ _))
  exact ⟨by linarith only [h₁,(abs_le.mp h₂).1], hcap C₀ R hR hR' j l hl Ω ω hu h₂⟩

variable {D : Type*} [Fintype D] {ν : ℕ × D → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {x v : ℕ × D → ℝ}

/-- The bound on the central pairs gives the weighted data integral for
normalized packet measures. The measures may have atoms on either
endpoint, or no atoms. -/
theorem cluster_data_of_pairs (F : D)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ) (hC : 0 ≤ C) (hβ : 0 < β)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k - 1))
    (hν : ∀ i, ∀ᵐ w ∂ν i, 1 ≤ w ∧ w ≤ A * freq R a i.1)
    (hcoeff : ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F) → x i ^ 2 + v i ^ 2 ≤
      (C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (i.1 - 1))) ^ 2) :
    ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q) ∂initialMeasure ν x v β) < ∞ := by
  refine cluster_data_of_finite (C := 2*C) F hγ.1 hγ.2.1 hφ.1 hφ.2 hfin
    hR ha hA hμ hβ hk hshift hν ?_
  intro i hi hne
  obtain ⟨hx,hv⟩ := components_le (by positivity) (hcoeff i hi hne)
  rw [mul_assoc, two_mul]
  exact add_le_add hx hv

end Damping.Sparse
