module

public import Kirchhoff.Gevrey.NecessaryDefs

@[expose] public section

/-!
# The spectral identities for a classical solution

We test the equation directly against each normalized sine function.
The domain estimates use two spatial derivatives on the closed string.
Both series assertions are actual sums.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Set Real MeasureTheory
open scoped ContDiff

variable {T t : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

private theorem coeff_derivative {v w : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Strip.rect T))
    (hw : ContinuousOn (Function.uncurry w) (Strip.rect T))
    (hd : ∀ r ∈ Ico 0 T, ∀ x ∈ Icc 0 π,
      HasDerivWithinAt (fun s => v s x) (w r x) (Ici 0) r)
    (n : ℕ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => coeff (v s) n) (coeff (w t) n) (Ici 0) t := by
  have hn : ContinuousOn (fun z : ℝ × ℝ => sine n z.2) (Strip.rect T) :=
    ((contDiff_sine (k := ∞) n).continuous.comp continuous_snd).continuousOn
  exact hasDerivWithinAt_spaceIntegral (u := fun r x => v r x * sine n x)
    (v := fun r x => w r x * sine n x) (hv.fun_mul hn) (hw.fun_mul hn)
    (fun r hr x hx => (hd r hr x (Ioo_subset_Icc_self hx)).mul_const _) ht

private theorem dirichlet_domain {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 π))
    (h₀ : f 0 = 0) (hπ : f π = 0) : InDomain 1 f := by
  refine ⟨Dirichlet.memLp_of_continuousOn hf.continuousOn, ?_⟩
  refine (summable_sq_coeff (memLp_laplacian hf)).congr fun n => ?_
  rw [coeff_laplacian hf h₀ hπ n, mode, mul_one, Real.rpow_two]

/-- Both terms in the higher energy are in their spectral domains. -/
theorem physical_domains (h : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    InDomain 1 (u t) ∧ InDomain (1/2) (velocity u t) := by
  have hv : ContDiffOn ℝ ∞ (velocity u t) (Icc 0 π) :=
    (Strip.smooth_velocity h.smooth).comp (f := fun x => (t, x))
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)
  exact ⟨dirichlet_domain (h.spatial_C2 ht) (h.boundary t ht).1 (h.boundary t ht).2,
    (dirichlet_domain (hv.of_le (by simp)) (h.velocity_boundary ht).1
      (h.velocity_boundary ht).2).of_le (by norm_num)⟩

private theorem coeff_acceleration (h : SmoothSolution u T u₀ u₁)
    (ht : t ∈ Ico 0 T) (n : ℕ) :
    coeff (acceleration u t) n =
      -(Comparison.stiffness T u t * freq n ^ 2 * coeff (u t) n) := by
  rw [Comparison.stiffness_eq h ht, mul_assoc, ← coeff_laplacian (h.spatial_C2 ht)
    (h.boundary t ht).1 (h.boundary t ht).2 n, coeff, coeff, ← integral_const_mul,
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [eq_neg_of_add_eq_zero_left (h.equation t ht x hx)]
  ring

/-- Projection onto every sine mode, including one-sided differentiation
at the initial time, and Parseval at both energy levels. -/
theorem physical_spectrum (h : SmoothSolution u T u₀ u₁) : (physical T u).Spectrum T := by
  constructor
  · intro t ht
    change Comparison.stiffness T u t ≤ √(1 + 2 * doubledEnergy u 0)
    rw [Comparison.stiffness_eq h ht, ← h.conserved ht, doubledEnergy]
    apply Real.le_sqrt_of_sq_le
    have hk : 0 ≤ ∫ x in Ioo 0 π, velocity u t x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    nlinarith
  · intro n t ht
    exact coeff_derivative h.smooth.continuousOn h.continuousOn_velocity
      (fun r hr x hx => (h.time r hr x hx).1) n ht
  · intro n t ht
    exact (coeff_derivative h.continuousOn_velocity h.continuousOn_acceleration
      (fun r hr x hx => (h.time r hr x hx).2) n ht).congr_deriv (coeff_acceleration h ht n)
  · intro t ht
    change HasSum _ (doubledEnergy u 0 - (Comparison.stiffness T u t - 1)^2 / 2)
    rw [← h.conserved ht, doubledEnergy, Comparison.stiffness_eq h ht, add_sub_cancel_left,
      add_sub_cancel_right, Dirichlet.strain_eq_normSq (h.spatial_C2 ht) (h.boundary t ht).1
        (h.boundary t ht).2]
    obtain ⟨hu,hv⟩ := h.energy_domains t ht
    refine ((hasSum_sq_coeff hv.1).add hu.2.hasSum).congr_fun fun n => ?_
    simp only [e, physical, mode_half, mul_pow]
  · intro t ht
    obtain ⟨hu,hv⟩ := physical_domains h ht
    refine (hv.2.hasSum.add hu.2.hasSum).congr_fun fun n => ?_
    simp only [e, physical, mode_half]
    rw [mode, mul_one, Real.rpow_two]
    ring

/-- Initial traces identify the physical modal weight exactly, even when
the representatives off the string have not been fixed. -/
theorem physical_weighted_iff {s r : ℝ} (h : SmoothSolution u T u₀ u₁) :
    (physical T u).Weighted s r ↔ GevreyData s r u₀ u₁ := by
  have hq (n : ℕ) : coeff (u 0) n = coeff u₀ n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (fun z => z * sine n x) (h.initial x (Ioo_subset_Icc_self hx)).1
  have hp (n : ℕ) : coeff (velocity u 0) n = coeff u₁ n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (fun z => z * sine n x) (h.initial x (Ioo_subset_Icc_self hx)).2
  simp only [Weighted, GevreyData, e, physical, hq, hp, add_comm (coeff u₁ _ ^ 2)]

theorem physical_weighted_of_data {s r : ℝ} (h : SmoothSolution u T u₀ u₁)
    (hw : GevreyData s r u₀ u₁) : (physical T u).Weighted s r :=
  (physical_weighted_iff h).mpr hw

#print axioms physical_weighted_of_data
#print axioms physical_spectrum
#print axioms physical_domains

end Kirchhoff.Necessary.Flow
