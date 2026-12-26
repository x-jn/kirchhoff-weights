module

public import Weights.Global
public import Weights.WaitSeries
public import Kirchhoff.SpatialGevrey.Moments

@[expose] public section

/-!
# The analytic endpoint

An arbitrary positive exponential radius for each individual L² datum
suffices. The common radius is decreased to absorb all three polynomial
powers in the global existence theorem.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter Real MeasureTheory
open scoped Topology

theorem FiniteWeight.sublinear {φ : ℝ → ℝ} (hf : FiniteWeight φ) (hw : IsWeight φ) :
    Tendsto (fun x => φ x / x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_tail hf) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact div_nonneg (hw.1 x hx) (zero_le_one.trans hx)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  obtain ⟨hi,he⟩ := weight_const_mass (φ x) (zero_lt_one.trans_le hx)
  rw [← he]
  refine setIntegral_mono_on hi (hf.mono_set (Ici_subset_Ici.mpr hx)) measurableSet_Ici ?_
  exact fun t ht => div_le_div_of_nonneg_right (hw.2 hx (hx.trans ht) ht) (sq_nonneg t)

theorem linear_divergent : IsWeight (fun x => x) ∧ ¬ FiniteWeight (fun x => x) := by
  have h : IsWeight (fun x => x) :=
    ⟨fun _ hx => zero_le_one.trans hx,fun _ _ _ _ h => h⟩
  refine ⟨h,fun hf => ?_⟩
  obtain ⟨x,hx,hy⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((hf.sublinear h).eventually (eventually_lt_nhds zero_lt_one))).exists
  change x / x < 1 at hy
  exact lt_irrefl 1 ((div_self hx.ne').symm.trans_lt hy)

def AnalyticDatum (f : ℝ → ℝ) : Prop :=
  MemLp f 2 stringMeasure ∧
  ∃ r : ℝ, 0 < r ∧ Summable (fun n => exp (2 * r * freq n) * coeff f n ^ 2)

theorem AnalyticDatum.sum {f : ℝ → ℝ} (hf : AnalyticDatum f) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, s ≤ r →
      Summable (fun n => exp (s * freq n) * freq n ^ 3 * coeff f n ^ 2) := by
  obtain ⟨_,r,hr,hs⟩ := hf
  refine ⟨r,hr,fun s hsr => ?_⟩
  let C := SpatialGevrey.growth 1 ((1/r:ℝ)^(1:ℝ)) 3
  refine Summable.of_nonneg_of_le (fun n => by have := freq_pos n; positivity)
    (fun n => ?_) (hs.mul_left C)
  have hn := freq_pos n
  have hm : freq n ^ 3 ≤ C * exp (r * freq n) := by
    simpa only [C,SpatialGevrey.weight,one_div,Real.rpow_one,inv_one,inv_inv] using
      SpatialGevrey.moment zero_lt_one (one_div_pos.mpr hr) n 3
  have hC := SpatialGevrey.growth_pos 1 (Real.rpow_pos_of_pos (one_div_pos.mpr hr) 1) 3
  rw [← mul_assoc C]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    _ ≤ exp (s * freq n) * (C * exp (r * freq n)) := mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ = C * exp (s * freq n + r * freq n) := by rw [exp_add,mul_left_comm]
    _ ≤ C * exp (2 * r * freq n) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_monotone (by
        linarith only [mul_le_mul_of_nonneg_right hsr hn.le])) hC.le

theorem analytic_initial_energy {f g : ℝ → ℝ} (hf : AnalyticDatum f) (hg : AnalyticDatum g) :
    ∃ r : ℝ, 0 < r ∧ InitialEnergy (fun x => x) r f g := by
  obtain ⟨r,hr,hf'⟩ := hf.sum
  obtain ⟨s,hs,hg'⟩ := hg.sum
  let a := min r s
  refine ⟨a,lt_min hr hs,hf.1,hg.1,Summable.of_nonneg_of_le
    (fun n => by have := freq_pos n; positivity) (fun n => ?_)
    ((hf' a (min_le_left _ _)).add (hg' a (min_le_right _ _)))⟩
  have hn : 1 ≤ freq n := by simp [freq]
  rw [mul_add]
  refine add_le_add (le_of_eq (by ring)) ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (sq_nonneg _)
  rw [pow_succ]
  exact le_mul_of_one_le_left (freq_pos n).le (one_le_pow₀ hn)

theorem analytic_global {f g : ℝ → ℝ} (hf : AnalyticDatum f) (hg : AnalyticDatum g) :
    GlobalString f g :=
  global_of_divergent linear_divergent.1 linear_divergent.2 (analytic_initial_energy hf hg)

end Kirchhoff.Weights

