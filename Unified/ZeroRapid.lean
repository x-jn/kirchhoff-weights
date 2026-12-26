module

public import Weights.GlobalLimitPropagation

@[expose] public section

/-!
# Uniform rapid bounds for the Fourier modes of a classical string

A bound at each fixed time would not be enough to lift the solution to
the spectral graph topology. We use the compact comparison and only the
initial time in the higher-domain hypothesis.
-/

noncomputable section
namespace Kirchhoff.Threshold.Zero

open Weights Set Filter MeasureTheory SpatialGevrey

variable {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T t : ℝ}

theorem initial_ae (hu : SmoothSolution u T f g) :
    u 0 =ᵐ[stringMeasure] f ∧ velocity u 0 =ᵐ[stringMeasure] g := by
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hu.initial x (Ioo_subset_Icc_self hx)).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hu.initial x (Ioo_subset_Icc_self hx)).2

theorem rapid (hu : SmoothSolution u T f g)
    (hd : ∀ q : ℝ, 0 ≤ q → InDomain q (u 0) ∧ InDomain q (velocity u 0)) :
    RapidOn T (fun s => coeff (u s)) ∧ RapidOn T (fun s => coeff (velocity u s)) := by
  have hf := moments_of_domains (f := u 0) fun q hq => (hd q hq).1
  have hg := moments_of_domains (f := velocity u 0) fun q hq => (hd q hq).2
  rw [StrongEvolution.coeff_eq_ae (initial_ae hu).1] at hf
  rw [StrongEvolution.coeff_eq_ae (initial_ae hu).2] at hg
  have aux (z : ℝ → ℕ → ℝ)
      (hz : ∀ t n, z t n ^ 2 ≤ coeff (u t) n ^ 2 + coeff (velocity u t) n ^ 2) :
      RapidOn T z := by
    intro τ hτ k
    obtain ⟨L,hL,hl⟩ := ClassicalModes.compact_bound hu hτ
    refine ⟨_,((hf (k+1)).add (hg (k+1))).mul_left (Real.sqrt L),?_⟩
    intro s hs n
    have h := (hz s n).trans (hl s hs n)
    have hn := freq_pos n
    have hsq : coeff f n ^ 2 + coeff g n ^ 2 ≤ (|coeff f n| + |coeff g n|)^2 := by
      linarith only [sq_abs (coeff f n),sq_abs (coeff g n),
        mul_nonneg (abs_nonneg (coeff f n)) (abs_nonneg (coeff g n))]
    have he : |z s n| ≤ Real.sqrt L * freq n * (|coeff f n| + |coeff g n|) := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hL.le,mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) hL.le)
    refine (mul_le_mul_of_nonneg_left he (pow_nonneg hn.le k)).trans_eq ?_
    rw [pow_succ]
    ring
  exact ⟨aux _ (fun _ _ => le_add_of_nonneg_right (sq_nonneg _)),
    aux _ (fun _ _ => le_add_of_nonneg_left (sq_nonneg _))⟩

theorem stiffness_eq (hu : SmoothSolution u T f g) (ht : t ∈ Ico 0 T) :
    Kirchhoff.Comparison.stiffness T u t =
      1 + modalStrain (fun s n => freq n * coeff (u s) n) t := by
  rw [Kirchhoff.Comparison.stiffness_eq hu ht,
    Dirichlet.strain_eq_normSq (hu.spatial_C2 ht) (hu.boundary t ht).1 (hu.boundary t ht).2]
  simp only [normSq,mode_half,modalStrain]

end Kirchhoff.Threshold.Zero

