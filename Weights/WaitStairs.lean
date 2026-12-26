module

public import Weights.WaitSchedule
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-!
# The threshold for a locally finite sequence of jumps

The admissible jumps can occur on arbitrarily sparse scales. Their sizes
are only required to be nonnegative. The test uses the full ENNReal sum
and applies on both sides of the threshold.
-/

noncomputable section
namespace Kirchhoff.Weights.Examples

open Filter Set MeasureTheory
open scoped ENNReal

def stair (b d : ℕ → ℝ) (x : ℝ) :=
  ∑' j, (Ici (b j)).indicator (fun _ => d j) x

variable {b d : ℕ → ℝ}

theorem stair_summable (hb : Tendsto b atTop atTop) (d : ℕ → ℝ) (x : ℝ) :
    Summable (fun j => (Ici (b j)).indicator (fun _ => d j) x) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.eventually (eventually_gt_atTop x))
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro j hj
  have h : x ∉ Ici (b j) := not_le.mpr (hN j (le_of_not_gt (mt Finset.mem_range.mpr hj)))
  exact indicator_of_notMem h _

private theorem stair_step_nonneg (hd : ∀ j, 0 ≤ d j) (j : ℕ) (x : ℝ) :
    0 ≤ (Ici (b j)).indicator (fun _ => d j) x := by
  by_cases h : x ∈ Ici (b j)
  · rw [indicator_of_mem h]
    exact hd j
  · rw [indicator_of_notMem h]

theorem stair_weight (hb : Tendsto b atTop atTop) (hd : ∀ j, 0 ≤ d j) :
    IsWeight (stair b d) := by
  refine ⟨fun x _ => tsum_nonneg (fun j => stair_step_nonneg hd j x), ?_⟩
  intro x _ y _ hxy
  refine (stair_summable hb d x).tsum_le_tsum ?_ (stair_summable hb d y)
  intro j
  by_cases h : x ∈ Ici (b j)
  · rw [indicator_of_mem h, indicator_of_mem (show y ∈ Ici (b j) from le_trans h hxy)]
  · rw [indicator_of_notMem h]
    exact stair_step_nonneg hd j y

theorem stair_integral (hb : Tendsto b atTop atTop)
    (hb1 : ∀ j, 1 ≤ b j) (hd : ∀ j, 0 ≤ d j) :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (stair b d x / x^2)) =
      ∑' j, ENNReal.ofReal (d j / b j) := by
  let t (j : ℕ) (x : ℝ) := (Ici (b j)).indicator (fun _ => d j) x / x ^ 2
  have htn (j : ℕ) (x : ℝ) : 0 ≤ t j x :=
    div_nonneg (stair_step_nonneg hd j x) (sq_nonneg _)
  have hte (j : ℕ) : t j = (Ici (b j)).indicator (fun x => d j / x ^ 2) := by
    funext x
    by_cases hx : x ∈ Ici (b j) <;> simp [t, hx]
  have hti (j : ℕ) : IntegrableOn (t j) (Ici 1) := by
    rw [hte]
    exact ((weight_const_mass (d j) (zero_lt_one.trans_le (hb1 j))).1.integrable_indicator
      measurableSet_Ici).integrableOn
  calc
    _ = ∫⁻ x in Ici (1:ℝ), ∑' j, ENNReal.ofReal (t j x) := by
      apply lintegral_congr
      intro x
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => htn j x)
        ((stair_summable hb d x).div_const (x ^ 2))]
      simp only [t, tsum_div_const, stair]
    _ = ∑' j, ∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (t j x) :=
      lintegral_tsum fun j => (hti j).1.aemeasurable.ennreal_ofReal
    _ = _ := by
      refine tsum_congr fun j => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hti j) (Eventually.of_forall (htn j)),
        hte, setIntegral_indicator measurableSet_Ici,
        inter_eq_self_of_subset_right (Ici_subset_Ici.mpr (hb1 j)),
        (weight_const_mass (d j) (zero_lt_one.trans_le (hb1 j))).2]

theorem finite_stair_iff (hb : Tendsto b atTop atTop)
    (hb1 : ∀ j, 1 ≤ b j) (hd : ∀ j, 0 ≤ d j) :
    FiniteWeight (stair b d) ↔ Summable (fun j => d j / b j) := by
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ici 1)] (fun x => stair b d x / x^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact div_nonneg ((stair_weight hb hd).1 _ hx) (sq_nonneg _)
  have hf := hasFiniteIntegral_iff_ofReal hn
  rw [stair_integral hb hb1 hd] at hf
  constructor
  · intro hi
    refine (ENNReal.summable_toReal (hf.mp hi.2).ne).congr fun j => ?_
    exact ENNReal.toReal_ofReal (div_nonneg (hd j) (zero_le_one.trans (hb1 j)))
  · intro hs
    have hm : Monotone (stair b d) := by
      intro x y hxy
      by_cases hx : 1 ≤ x
      · exact (stair_weight hb hd).2 hx (hx.trans hxy) hxy
      have hz : stair b d x = 0 := by
        trans ∑' _ : ℕ, (0 : ℝ)
        · exact tsum_congr fun j => indicator_of_notMem
            (show x ∉ Ici (b j) from fun h => hx ((hb1 j).trans h)) _
        exact tsum_zero
      rw [hz]
      exact tsum_nonneg fun j => stair_step_nonneg hd j y
    exact ⟨(hm.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable,
      hf.mpr hs.tsum_ofReal_lt_top⟩

end Kirchhoff.Weights.Examples
