module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# The decreasing tail used to select the waits

All assertions about a tail use explicit integrability hypotheses.
The weight need only be specified on the closed ray starting at one.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory
open scoped Topology

/-- Tail of the integral of the weight divided by the squared frequency. -/
def tail (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ r in Ici x, f r / r^2

/-- Enlarge a positive weight by the reciprocal square root of its tail. -/
def boost (f : ℝ → ℝ) (x : ℝ) : ℝ := f x / Real.sqrt (tail f x)

variable {f : ℝ → ℝ}

theorem tail_sub (hf : IntegrableOn (fun r => f r / r^2) (Ici 1))
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    tail f x - tail f y = ∫ r in x..y, f r / r^2 := by
  rw [tail, tail, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  exact intervalIntegral.integral_Ioi_sub_Ioi
    (hf.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hx))) hxy

theorem tendsto_tail (hf : IntegrableOn (fun r => f r / r^2) (Ici 1)) :
    Tendsto (tail f) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => ∫ r in 1..x, f r / r^2) atTop (𝓝 (tail f 1)) := by
    rw [tail, integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi _ (hf.mono_set Ioi_subset_Ici_self) tendsto_id
  simpa only [sub_self] using (h.const_sub (tail f 1)).congr'
    (show (fun x => tail f 1 - ∫ r in 1..x, f r / r^2) =ᶠ[atTop] tail f from by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [← tail_sub hf le_rfl hx, sub_sub_cancel])

theorem tail_pos (hp : ∀ x ∈ Ici (1:ℝ), 0 < f x)
    (hf : IntegrableOn (fun r => f r / r^2) (Ici 1))
    {x : ℝ} (hx : 1 ≤ x) : 0 < tail f x := by
  have hpos (t : ℝ) (ht : t ∈ Ici x) : 0 < f t / t ^ 2 :=
    div_pos (hp t (hx.trans ht)) (pow_pos (zero_lt_one.trans_le (hx.trans ht)) _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht => (hpos t ht).le)
    (hf.mono_set (Ici_subset_Ici.mpr hx))).2 ?_
  have hs : Ici x ⊆ Function.support (fun t => f t / t ^ 2) :=
    fun t ht => (hpos t ht).ne'
  rw [inter_eq_self_of_subset_right hs, Real.volume_Ici]
  exact ENNReal.zero_lt_top

theorem tail_antitoneOn (hp : ∀ x ∈ Ici (1:ℝ), 0 < f x)
    (hf : IntegrableOn (fun r => f r / r^2) (Ici 1)) :
    AntitoneOn (tail f) (Ici 1) := by
  intro x hx y _ hxy
  apply setIntegral_mono_set (hf.mono_set (Ici_subset_Ici.mpr hx))
  · exact ae_restrict_of_forall_mem measurableSet_Ici fun t ht =>
      div_nonneg (hp t (le_trans hx ht)).le (sq_nonneg _)
  · exact Eventually.of_forall fun _ ht => le_trans hxy ht

theorem boost_pos (hp : ∀ x ∈ Ici (1:ℝ), 0 < f x)
    (hf : IntegrableOn (fun r => f r / r^2) (Ici 1))
    {x : ℝ} (hx : 1 ≤ x) : 0 < boost f x :=
  div_pos (hp x hx) (Real.sqrt_pos.2 (tail_pos hp hf hx))

theorem boost_monotoneOn (hp : ∀ x ∈ Ici (1:ℝ), 0 < f x)
    (hm : MonotoneOn f (Ici 1)) (hf : IntegrableOn (fun r => f r / r^2) (Ici 1)) :
    MonotoneOn (boost f) (Ici 1) := by
  intro x hx y hy hxy
  exact (div_le_div_of_nonneg_right (hm hx hy hxy) (Real.sqrt_nonneg _)).trans
    (div_le_div_of_nonneg_left (hp _ hy).le (Real.sqrt_pos.2 (tail_pos hp hf hy))
      (Real.sqrt_le_sqrt (tail_antitoneOn hp hf hx hy hxy)))

end Kirchhoff.Weights
