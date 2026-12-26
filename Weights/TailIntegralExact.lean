module

public import Weights.TailIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact integral of the enlarged weight

The finite-interval calculation works with a locally absolutely continuous
primitive. No continuity of the density at a jump is needed. Nonnegativity
then supplies integrability at infinity before evaluating the infinite tail.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory
open scoped Topology

variable {f : ℝ → ℝ}

/-- Integrate the transformed density over a finite interval, including
possible jump points, by using the a.e. derivative of the primitive. -/
theorem boost_interval (hp : ∀ x ∈ Ici (1:ℝ), 0 < f x)
    (hf : IntegrableOn (fun r => f r / r^2) (Ici 1))
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun r => boost f r / r^2) volume x y ∧
    (∫ r in x..y, boost f r / r^2) = 2 * Real.sqrt (tail f x) - 2 * Real.sqrt (tail f y) := by
  have hi : IntervalIntegrable (fun r => f r / r^2) volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2
      (hf.mono_set (fun t ht => hx.trans ht.1.le))
  let g (t : ℝ) := tail f x - ∫ r in x..t, f r / r^2
  have he (t : ℝ) (ht : t ∈ uIcc x y) : g t = tail f t := by
    rw [uIcc_of_le hxy] at ht
    unfold g
    rw [← tail_sub hf hx ht.1, sub_sub_cancel]
  have hc : AbsolutelyContinuousOnInterval (fun _ => tail f x) x y :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  have hg : AbsolutelyContinuousOnInterval g x y :=
    hc.sub (hi.absolutelyContinuousOnInterval_intervalIntegral (c := x) (by simp))
  have hpos : 0 < tail f y := tail_pos hp hf (hx.trans hxy)
  have hm : MapsTo g (uIcc x y) (Icc (tail f y) (tail f x)) := by
    intro t ht
    rw [he t ht]
    rw [uIcc_of_le hxy] at ht
    have ha := tail_antitoneOn hp hf
    exact ⟨ha (hx.trans ht.1) (hx.trans hxy) ht.2, ha hx (hx.trans ht.1) ht.1⟩
  have hs : ContDiffOn ℝ 1 Real.sqrt (Icc (tail f y) (tail f x)) :=
    fun z hz => (Real.contDiffAt_sqrt (hpos.trans_le hz.1).ne').contDiffWithinAt
  obtain ⟨L,hL⟩ := hs.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  let G (t : ℝ) := -2 * Real.sqrt (g t)
  have hG : AbsolutelyContinuousOnInterval G x y :=
    (hL.comp_absolutelyContinuousOnInterval hm hg).const_mul (-2)
  have hd : deriv G =ᵐ[volume.restrict (uIoc x y)] (fun t => boost f t / t^2) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hi.ae_hasDerivAt_integral] with t hdt ht
    have ht' : t ∈ uIcc x y := Ioc_subset_Icc_self ht
    have hg' : HasDerivAt g (-(f t / t^2)) t :=
      (hdt ht' x (by simp)).const_sub (tail f x)
    have hgt := hpos.trans_le (hm ht').1
    have hG' : HasDerivAt G (-2 * (-(f t / t^2) / (2 * Real.sqrt (g t)))) t :=
      (hg'.sqrt hgt.ne').const_mul (-2)
    rw [hG'.deriv, he t ht', boost]
    simp only [div_eq_mul_inv, mul_inv_rev, neg_mul, mul_neg, neg_neg]
    ring
  refine ⟨hG.intervalIntegrable_deriv.congr_ae hd, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hd, hG.integral_deriv_eq_sub]
  unfold G
  rw [he x (by simp), he y (by simp)]
  ring

/-- The transformed density is integrable on the whole ray. -/
theorem boost_integrable (hp : ∀ x ∈ Ici (1:ℝ), 0 < f x)
    (hf : IntegrableOn (fun r => f r / r^2) (Ici 1)) :
    IntegrableOn (fun r => boost f r / r^2) (Ici 1) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (2 * Real.sqrt (tail f 1)) 1 ?_ (tendsto_id (α := ℝ) (x := atTop)) ?_
  · intro y
    by_cases hy : 1 ≤ y
    · exact (boost_interval hp hf le_rfl hy).1.left
    · simp [Ioc_eq_empty (not_lt.mpr (le_of_not_ge hy))]
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    change (∫ r in (1:ℝ)..y, ‖boost f r / r^2‖) ≤ _
    have h : (∫ r in (1:ℝ)..y, ‖boost f r / r^2‖) =
        ∫ r in (1:ℝ)..y, boost f r / r^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hy]
      exact fun r hr => Real.norm_of_nonneg
        (div_nonneg (boost_pos hp hf hr.1).le (sq_nonneg r))
    rw [h, (boost_interval hp hf le_rfl hy).2]
    exact sub_le_self _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- Equation (Phi), in the real integral with integrability proved above. -/
theorem tail_boost (hp : ∀ x ∈ Ici (1:ℝ), 0 < f x)
    (hf : IntegrableOn (fun r => f r / r^2) (Ici 1))
    {x : ℝ} (hx : 1 ≤ x) : tail (boost f) x = 2 * Real.sqrt (tail f x) := by
  have H := (tendsto_tail (boost_integrable hp hf)).const_sub (tail (boost f) x)
  have K := ((tendsto_tail hf).sqrt.const_mul 2).const_sub (2 * Real.sqrt (tail f x))
  have he : (fun y => tail (boost f) x - tail (boost f) y) =ᶠ[atTop]
      (fun y => 2 * Real.sqrt (tail f x) - 2 * Real.sqrt (tail f y)) := by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact (tail_sub (boost_integrable hp hf) hx hy).trans (boost_interval hp hf hx hy).2
  simpa only [Real.sqrt_zero, mul_zero, sub_zero] using tendsto_nhds_unique (H.congr' he) K

end Kirchhoff.Weights
