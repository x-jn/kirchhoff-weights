module

public import Damping.StringDefs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Multiplication of the two components in the string graph norm

The displacement and velocity are allowed different multipliers.
The estimates include the displacement at frequency zero.
-/

noncomputable section
namespace Damping.Terminal
open Set Filter MeasureTheory Local
open scoped Topology

abbrev natFreq (n : ℕ) : ℝ := n

def graphSq (n : ℕ) (x v : ℝ) := ‖x‖^2 + density (natFreq n) x v

theorem graphSq_nonneg (n : ℕ) (x v : ℝ) : 0 ≤ graphSq n x v := by
  unfold graphSq density natFreq
  positivity

theorem graph_expansion (n : ℕ) (x y : ℝ) :
    graphSq n x y = x^2 + (1 + (n : ℝ)) * (((n : ℝ) * x)^2 + y^2) := by
  simp only [graphSq, density, natFreq, smul_eq_mul, Real.norm_eq_abs, sq_abs]

theorem graph_scale_bound (b d : ℝ) (n : ℕ) (x y : ℝ) :
    graphSq n (x / b) (y / d) ≤ (b⁻¹ ^ 2 + d⁻¹ ^ 2) * graphSq n x y := by
  have h₀ : 0 ≤ d⁻¹ ^ 2 * x^2 := by positivity
  have h₁ : 0 ≤ (1 + (n : ℝ)) * (d⁻¹ ^ 2 * ((n : ℝ)*x)^2 + b⁻¹ ^ 2 * y^2) :=
    by positivity
  rw [graph_expansion, graph_expansion, div_eq_mul_inv, div_eq_mul_inv]
  linarith only [h₀, h₁]

theorem graph_difference_bound (n : ℕ) (x v X V : ℝ) :
    graphSq n (x-X) (v-V) ≤ 2 * (graphSq n x v + graphSq n X V) := by
  have h := mul_nonneg (show (0 : ℝ) ≤ 1 + n by positivity)
    (add_nonneg (sq_nonneg (((n : ℝ)*x) + n*X)) (sq_nonneg (v+V)))
  simp only [graph_expansion]
  linarith only [sq_nonneg (x+X), h]

variable {u v U V : ℕ → ℝ}

theorem graph_integrable (h : InDomain Measure.count natFreq u v) :
    Integrable (fun n => graphSq n (u n) (v n)) Measure.count :=
  h.disp.add h.weighted

theorem graph_domain (h : Integrable (fun n => graphSq n (u n) (v n)) Measure.count) :
    InDomain Measure.count natFreq u v := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,
    (measurable_of_countable _).aestronglyMeasurable, ?_, ?_⟩
  · apply h.mono_nonneg (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall (fun n => sq_nonneg _))
    refine Eventually.of_forall (fun n => le_add_of_nonneg_right ?_)
    unfold density natFreq
    positivity
  · apply h.mono_nonneg (measurable_of_countable _).aestronglyMeasurable
    · refine Eventually.of_forall (fun n => ?_)
      unfold density natFreq
      positivity
    · exact Eventually.of_forall (fun n => le_add_of_nonneg_left (sq_nonneg _))

theorem divided_domain (b d : ℝ) (h : InDomain Measure.count natFreq u v) :
    InDomain Measure.count natFreq (fun n => u n / b) (fun n => v n / d) := by
  apply graph_domain
  refine ((graph_integrable h).const_mul (b⁻¹ ^ 2 + d⁻¹ ^ 2)).mono_nonneg
    (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun n => graphSq_nonneg n _ _) ?_
  exact Eventually.of_forall fun n => graph_scale_bound b d n (u n) (v n)

theorem graph_difference_integrable
    (h : InDomain Measure.count natFreq u v) (h' : InDomain Measure.count natFreq U V) :
    Integrable (fun n => graphSq n (u n - U n) (v n - V n)) Measure.count := by
  refine (((graph_integrable h).add (graph_integrable h')).const_mul 2).mono_nonneg
    (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun n => graphSq_nonneg n _ _) ?_
  exact Eventually.of_forall fun n => graph_difference_bound n (u n) (v n) (U n) (V n)

theorem divided_graph_le (b d : ℝ) (h : InDomain Measure.count natFreq u v)
    (h' : InDomain Measure.count natFreq U V) :
    (∫ n, graphSq n (u n / b - U n / b) (v n / d - V n / d) ∂Measure.count) ≤
      (b⁻¹ ^ 2 + d⁻¹ ^ 2) *
        ∫ n, graphSq n (u n - U n) (v n - V n) ∂Measure.count := by
  rw [← integral_const_mul]
  apply integral_mono
    (graph_difference_integrable (divided_domain b d h) (divided_domain b d h'))
    ((graph_difference_integrable h h').const_mul _)
  intro n
  change graphSq n (u n / b - U n / b) (v n / d - V n / d) ≤ _
  rw [← sub_div, ← sub_div]
  exact graph_scale_bound _ _ _ _ _

/-- The integral in the Kirchhoff coefficient scales by the square of the
inverse displacement factor. -/
theorem strain_div (u : ℕ → ℝ) {b β : ℝ} (hb : b^2 = β) :
    strain Measure.count natFreq (fun n => u n / b) =
      strain Measure.count natFreq u / β := by
  unfold strain
  rw [div_eq_mul_inv (∫ n, _ ∂Measure.count), ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  rw [← mul_div_assoc, div_pow, hb, div_eq_mul_inv]

variable {b T t : ℝ}

theorem scale_time_mem (hb : 0 < b) (ht : t ∈ Ico 0 (b * T)) : t / b ∈ Ico 0 T :=
  ⟨div_nonneg ht.1 hb.le, (div_lt_iff₀' hb).mpr ht.2⟩

theorem scale_time_tendsto (hb : 0 < b) (t T : ℝ) :
    Tendsto (fun s : ℝ => s / b) (𝓝[Ico 0 (b * T)] t) (𝓝[Ico 0 T] (t / b)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨(continuous_id.div_const b).continuousWithinAt.tendsto,
    (eventually_mem_nhdsWithin).mono (fun _ h => scale_time_mem hb h)⟩

variable {u₀ v₀ : ℕ → ℝ} {m : ℝ → ℝ} {g : ℕ → ℝ}
  {w z : ℝ → ℕ → ℝ}

theorem continuity_scale (hb : 0 < b) (d : ℝ)
    (h : IsSolution Measure.count natFreq g m (Ico 0 T) 0 u₀ v₀ w z)
    (ht : t ∈ Ico 0 (b * T)) :
    Tendsto (fun s => ∫ n, graphSq n
        (w (s / b) n / b - w (t / b) n / b)
        (z (s / b) n / d - z (t / b) n / d) ∂Measure.count)
      (𝓝[Ico 0 (b * T)] t) (𝓝 0) := by
  have htb := scale_time_mem hb ht
  have hbase := (h.cont _ htb).comp (scale_time_tendsto hb t T)
  have hscaled := hbase.const_mul (b⁻¹ ^ 2 + d⁻¹ ^ 2)
  rw [mul_zero] at hscaled
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
    (Eventually.of_forall fun s => integral_nonneg (fun n => graphSq_nonneg _ _ _)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact divided_graph_le b d (h.domain _ (scale_time_mem hb hs)) (h.domain _ htb)

end Damping.Terminal
