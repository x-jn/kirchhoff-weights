module

public import Damping.Arcs
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

/-!
# Computing the active parameter from old coordinates

The velocity squares enter separately from the displacement squares.
Changes of the nonlinear potential are estimated on the interval between
the two actual masses. The second mass can be at a possible first exit.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Finset Damping.Arcs

structure State (ι : Type*) where
  z : ι → ℝ × ℝ
  energy : ℝ

variable {ι : Type*}

def component (I : Finset ι) (f : (ℝ × ℝ) → ℝ) (z : ι → ℝ × ℝ) : ℝ :=
  ∑ i ∈ I, f (z i) ^ 2

def values (β E X V : ℝ) : ℝ × ℝ := (β + X, E - V - potential β X)

def parameter (I : Finset ι) (β : ℝ) (s : State ι) : ℝ × ℝ :=
  values β s.energy (component I Prod.fst s.z) (component I Prod.snd s.z)

theorem component_nonneg (I : Finset ι) (f : (ℝ × ℝ) → ℝ) (z : ι → ℝ × ℝ) :
    0 ≤ component I f z := sum_nonneg fun _ _ => sq_nonneg _

theorem fst_le (z : ℝ × ℝ) : |z.1| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_fst_le _

theorem snd_le (z : ℝ × ℝ) : |z.2| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_snd_le _

theorem values_change {β E E' X Y V W B : ℝ} (hX : |X| ≤ B) (hY : |Y| ≤ B) :
    ‖values β E X V - values β E' Y W‖ ≤
      |E-E'| + |V-W| + (1 + |β| + B) * |X-Y| := by
  have hB := (abs_nonneg X).trans hX
  have h₁ : |potential β X - potential β Y| ≤ (1+|β|+B) * |X-Y| := by
    rw [show potential β X - potential β Y = (β + (X+Y)/2) * (X-Y) by
      unfold potential; ring, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have ht := abs_add_le β ((X+Y)/2)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
    linarith only [ht,abs_add_le X Y,hX,hY]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · change |β + X - (β + Y)| ≤ _
    rw [add_sub_add_left_eq_sub]
    exact (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ 1 + |β| + B by
      linarith only [abs_nonneg β,hB])).trans (le_add_of_nonneg_left (by positivity))
  · change |E-V-potential β X - (E'-W-potential β Y)| ≤ _
    rw [show E-V-potential β X - (E'-W-potential β Y) =
      (E-E'-(V-W))-(potential β X-potential β Y) by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) h₁)

variable {I : Finset ι} {ε ρ : ι → ℝ} {x y : ι → ℝ × ℝ}
    {B C r : ℝ}

theorem component_le (f : (ℝ × ℝ) → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖)
    (hx : ∀ i ∈ I, ‖x i‖ ≤ B * ε i ^ 2)
    (he : ∑ i ∈ I, ε i ^ 4 ≤ 1) : component I f x ≤ B ^ 2 := by
  calc
    _ ≤ ∑ i ∈ I, B ^ 2 * ε i ^ 4 := by
      refine sum_le_sum fun i hi => ?_
      have h := pow_le_pow_left₀ (abs_nonneg _) ((hf _).trans (hx i hi)) 2
      rw [sq_abs, mul_pow, ← pow_mul] at h
      exact h
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (sq_nonneg _) he

theorem component_change (f : (ℝ × ℝ) → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖)
    (hf' : ∀ z w, f z - f w = f (z-w)) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : ∀ i ∈ I, ‖x i‖ ≤ B * ε i ^ 2) (hy : ∀ i ∈ I, ‖y i‖ ≤ ε i ^ 2)
    (hΔ : ∀ i ∈ I, ‖x i - y i‖ ≤ C * ρ i * ε i ^ 2)
    (he : ∑ i ∈ I, ρ i * ε i ^ 4 ≤ r) :
    |component I f x - component I f y| ≤ ((B+1)*C) * r := by
  unfold component
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (show 0 ≤ (B+1)*C by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sq_sub_sq, abs_mul, hf']
  have h := ((abs_add_le _ _).trans (add_le_add ((hf _).trans (hx i hi))
    ((hf _).trans (hy i hi))))
  exact (mul_le_mul h ((hf _).trans (hΔ i hi)) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

end Kirchhoff.Unified.Forecast
