module

public import Weights.DomainLtwo
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Bounded multipliers on the scalar L² model

Both continuous functions and indicators act by multiplication. On a real
scalar L² space the resulting operators are symmetric.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.ScalarL2

open MeasureTheory
open scoped InnerProductSpace unitInterval

variable {μ : Measure I} {f : I → ℝ} {M : ℝ}

theorem mul_mem (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ M) {g : I → ℝ}
    (hg : MemLp g 2 μ) : MemLp (fun t => f t * g t) 2 μ := by
  apply hg.of_le_mul (c := M) (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun t => by
    change ‖f t * g t‖ ≤ M * ‖g t‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

def multiply (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ M) (g : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  MemLp.toLp _ (mul_mem hf hb (Lp.memLp g))

theorem multiply_ae (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ M) (g : Lp ℝ 2 μ) :
    multiply hf hb g =ᵐ[μ] fun t => f t * g t := MemLp.coeFn_toLp _

def multiplierLinear (μ : Measure I) (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ M) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := multiply hf hb
  map_add' u v := by
    apply Lp.ext
    filter_upwards [multiply_ae hf hb (u + v), Lp.coeFn_add u v,
      Lp.coeFn_add (multiply hf hb u) (multiply hf hb v), multiply_ae hf hb u,
      multiply_ae hf hb v] with t h1 h2 h3 h4 h5
    simp only [h1, h2, h3, Pi.add_apply, h4, h5, mul_add]
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [multiply_ae hf hb (a • u), Lp.coeFn_smul a u,
      Lp.coeFn_smul a (multiply hf hb u), multiply_ae hf hb u] with t h1 h2 h3 h4
    change multiply hf hb (a • u) t = (a • multiply hf hb u : Lp ℝ 2 μ) t
    rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul, mul_left_comm]

def multiplier (μ : Measure I) (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ M) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (multiplierLinear μ hf hb).mkContinuous M fun g => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    change ∀ᵐ t ∂μ, ‖multiply hf hb g t‖ ≤ M * ‖g t‖
    filter_upwards [multiply_ae hf hb g] with t ht
    rw [ht, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

theorem multiplier_ae (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ M) (u : Lp ℝ 2 μ) :
    multiplier μ hf hb u =ᵐ[μ] fun t => f t * u t := multiply_ae hf hb u

theorem multiplier_symm (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ M) (u v : Lp ℝ 2 μ) :
    ⟪multiplier μ hf hb u, v⟫_ℝ = ⟪u, multiplier μ hf hb v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae hf hb u, multiplier_ae hf hb v] with t hu hv
  rw [hu, hv, Real.inner_apply, Real.inner_apply, mul_assoc, mul_left_comm]

def cmul (μ : Measure I) (a : C(I, ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  multiplier μ a.continuous.measurable a.norm_coe_le_norm

theorem cmul_ae (a : C(I, ℝ)) (u : Lp ℝ 2 μ) :
    cmul μ a u =ᵐ[μ] fun t => a t * u t :=
  multiplier_ae a.continuous.measurable a.norm_coe_le_norm u

theorem cmul_symm (a : C(I, ℝ)) (u v : Lp ℝ 2 μ) :
    ⟪cmul μ a u, v⟫_ℝ = ⟪u, cmul μ a v⟫_ℝ :=
  multiplier_symm a.continuous.measurable a.norm_coe_le_norm u v

theorem cmul_continuousMap [IsFiniteMeasure μ] (a b : C(I, ℝ)) :
    cmul μ a (ContinuousMap.toLp 2 μ ℝ b) = ContinuousMap.toLp 2 μ ℝ (a * b) := by
  apply Lp.ext
  filter_upwards [cmul_ae a (ContinuousMap.toLp 2 μ ℝ b), b.coeFn_toLp (p := 2) (𝕜 := ℝ) μ,
    (a * b).coeFn_toLp (p := 2) (𝕜 := ℝ) μ] with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

variable {s : Set I}

theorem indicator_bound (s : Set I) (t : I) : ‖s.indicator (fun _ => (1 : ℝ)) t‖ ≤ 1 := by
  by_cases ht : t ∈ s <;> simp [ht]

def cut (μ : Measure I) (hs : MeasurableSet s) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  multiplier μ (measurable_const.indicator hs) (indicator_bound s)

theorem cut_ae (hs : MeasurableSet s) (u : Lp ℝ 2 μ) :
    cut μ hs u =ᵐ[μ] s.indicator u := by
  unfold cut
  filter_upwards [multiplier_ae (measurable_const.indicator hs) (indicator_bound s) u]
    with t ht
  rw [ht]
  by_cases h : t ∈ s <;> simp [h]

theorem cut_continuousMap [IsFiniteMeasure μ] (hs : MeasurableSet s) (a : C(I, ℝ)) :
    cut μ hs (ContinuousMap.toLp 2 μ ℝ a) = cmul μ a (chi μ hs) := by
  apply Lp.ext
  filter_upwards [cut_ae hs (ContinuousMap.toLp 2 μ ℝ a),
    a.coeFn_toLp (p := 2) (𝕜 := ℝ) μ, cmul_ae a (chi μ hs), chi_ae (μ := μ) hs]
    with t h1 h2 h3 h4
  rw [h1, h3, h4]
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, h2, mul_one]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]

end Kirchhoff.Weights.ScalarL2
