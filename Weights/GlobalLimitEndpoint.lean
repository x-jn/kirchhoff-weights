module

public import Weights.GlobalLimitPropagation
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-!
# Endpoint limits of every individual Fourier coefficient

Only the conserved energy and the modal equation are used. The uniform
bounds on a fixed mode give a Lipschitz extension through the endpoint,
with no claim of a frequency-independent Lipschitz constant.
-/

noncomputable section
namespace Kirchhoff.Weights.ClassicalModes

open Filter Set MeasureTheory
open scoped Topology NNReal

variable {u : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {t T : ℝ}

def displaced (u : ℝ → ℝ → ℝ) (t : ℝ) (n : ℕ) := freq n * coeff (u t) n

def speed (u : ℝ → ℝ → ℝ) (t : ℝ) (n : ℕ) := coeff (velocity u t) n

theorem energy_sums (hu : SmoothSolution u T f g) (ht : t ∈ Ico 0 T) :
    HasSum (fun n => displaced u t n ^ 2) (strain (u t)) ∧
    HasSum (fun n => speed u t n ^ 2)
      (∫ x in Ioo 0 Real.pi, velocity u t x ^ 2) := by
  obtain ⟨hf,hg⟩ := hu.energy_domains t ht
  refine ⟨?_,hasSum_sq_coeff hg.1⟩
  rw [Dirichlet.strain_eq_normSq (hu.spatial_C2 ht) (hu.boundary t ht).1 (hu.boundary t ht).2]
  simpa only [normSq,mode_half,displaced] using hf.2.hasSum

theorem uniform (hu : SmoothSolution u T f g) (ht : t ∈ Ico 0 T) (n : ℕ) :
    |displaced u t n| ≤ 1 + doubledEnergy u 0 ∧
    |speed u t n| ≤ 1 + doubledEnergy u 0 ∧
    |Kirchhoff.Comparison.stiffness T u t| ≤ 1 + doubledEnergy u 0 := by
  obtain ⟨hx,hv⟩ := energy_sums hu ht
  have h₁ := hx.summable.le_tsum n (fun _ _ => sq_nonneg _)
  have h₂ := hv.summable.le_tsum n (fun _ _ => sq_nonneg _)
  rw [hx.tsum_eq] at h₁
  rw [hv.tsum_eq] at h₂
  have hx₀ := (sq_nonneg _).trans h₁
  have hv₀ := (sq_nonneg _).trans h₂
  rw [← hu.conserved ht,doubledEnergy,Kirchhoff.Comparison.stiffness_eq hu ht,
    abs_of_nonneg (add_nonneg zero_le_one hx₀)]
  have h₃ := sq_nonneg (strain (u t))
  refine ⟨?_,?_,?_⟩
  · nlinarith only [h₁,hv₀,h₃,sq_abs (displaced u t n),sq_nonneg (|displaced u t n| - 1/2)]
  · nlinarith only [h₂,hx₀,h₃,sq_abs (speed u t n),sq_nonneg (|speed u t n| - 1/2)]
  · linarith only [hv₀,h₃]

theorem endpoint_of_bound {z d : ℝ → ℝ} {M : ℝ} (hT : 0 < T)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt z (d t) (Ici 0) t)
    (hb : ∀ t ∈ Ico 0 T, |d t| ≤ M) :
    ∃ y : ℝ, Tendsto z (𝓝[<] T) (𝓝 y) := by
  let K : ℝ≥0 := ⟨max M 0,le_max_right _ _⟩
  have h : LipschitzOnWith K z (Ico 0 T) := by
    apply (convex_Ico (𝕜 := ℝ) 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := d) (fun _ ht => (hd _ ht).mono Ico_subset_Ici_self)
    intro t ht
    change ‖d t‖ ≤ max M 0
    rw [Real.norm_eq_abs]
    exact (hb t ht).trans (le_max_left _ _)
  obtain ⟨w,hw,he⟩ := h.extend_real
  refine ⟨w T,(hw.continuous.continuousWithinAt (x := T) (s := Iio T)).tendsto.congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  exact (he ht).symm

theorem endpoint (hu : SmoothSolution u T f g) (hT : 0 < T) :
    ∃ a b : ℕ → ℝ, (∀ n, Tendsto (fun t => displaced u t n) (𝓝[<] T) (𝓝 (a n))) ∧
      ∀ n, Tendsto (fun t => speed u t n) (𝓝[<] T) (𝓝 (b n)) := by
  let C := 1 + doubledEnergy u 0
  have h₀ : 0 ≤ C := (abs_nonneg _).trans (uniform hu ⟨le_rfl,hT⟩ 0).1
  have hx (n : ℕ) : ∃ y : ℝ, Tendsto (fun t => displaced u t n) (𝓝[<] T) (𝓝 y) := by
    refine endpoint_of_bound hT (M := freq n * C)
      (d := fun t => freq n * speed u t n)
      (fun _ ht => (derivatives hu ht n).1.const_mul _) ?_
    intro t ht
    rw [abs_mul,abs_of_pos (freq_pos n)]
    exact mul_le_mul_of_nonneg_left (uniform hu ht n).2.1 (freq_pos n).le
  have hv (n : ℕ) : ∃ y : ℝ, Tendsto (fun t => speed u t n) (𝓝[<] T) (𝓝 y) := by
    refine endpoint_of_bound hT (M := C * freq n * C)
      (d := fun t => -Kirchhoff.Comparison.stiffness T u t * freq n * displaced u t n) ?_ ?_
    · intro t ht
      exact (derivatives hu ht n).2.congr_deriv (by unfold displaced; ring)
    intro t ht
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (freq_pos n)]
    have h := uniform hu ht n
    exact mul_le_mul (mul_le_mul_of_nonneg_right h.2.2 (freq_pos n).le)
      h.1 (abs_nonneg _) (mul_nonneg h₀ (freq_pos n).le)
  choose a ha using hx
  choose b hb using hv
  exact ⟨a,b,ha,hb⟩

end Kirchhoff.Weights.ClassicalModes

