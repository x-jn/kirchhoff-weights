module

public import Damping.RegularityExchange
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Strong differentiation of spectral trajectories

The derivative is recovered from all scalar pairings by applying the mean
value bound to the remainder itself as a test vector. This proof works on
arbitrary measure spaces and keeps the one-sided derivatives at endpoints.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Damping.Local.Lift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ}

/-- Weak differentiation and norm continuity of the proposed derivative
imply norm differentiation. -/
theorem strong_of_inner {U V : ℝ → E} (hJ : J.OrdConnected)
    (hd : ∀ z : E, ∀ t ∈ J, HasDerivWithinAt (fun r => ⟪U r, z⟫) ⟪V t, z⟫ J t)
    (hV : ContinuousOn V J) (t : ℝ) (ht : t ∈ J) :
    HasDerivWithinAt U (V t) J t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hV t ht) ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with s hs hst
  let z := U s - U t - (s - t) • V t
  change ‖z‖ ≤ ε * ‖s - t‖
  have hsub := hJ.uIcc_subset ht hs
  let F := fun r => ⟪U r, z⟫ - (r - t) * ⟪V t, z⟫
  have hder (r : ℝ) (hr : r ∈ uIcc t s) :
      HasDerivWithinAt F ⟪V r - V t, z⟫ (uIcc t s) r := by
    rw [inner_sub_left]
    apply ((hd z r (hsub hr)).mono hsub).sub
    simpa using ((hasDerivWithinAt_id r (uIcc t s)).sub_const t).mul_const ⟪V t, z⟫
  have hbound (r : ℝ) (hr : r ∈ uIcc t s) : ‖⟪V r - V t, z⟫‖ ≤ ε * ‖z‖ := by
    have hrt : dist r t < δ := by
      change dist s t < δ at hst
      rw [Real.dist_eq, abs_lt] at hst ⊢
      rcases mem_uIcc.mp hr with h | h <;> constructor <;> linarith
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    exact (hclose (hsub hr) hrt).le
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound (convex_uIcc t s) left_mem_uIcc right_mem_uIcc
  have hrem : F s - F t = ⟪z, z⟫ := by
    have h := inner_sub_left (𝕜 := ℝ) (U s - U t) ((s - t) • V t) z
    change F s - F t = ⟪U s - U t - (s - t) • V t, z⟫
    rw [h, inner_sub_left, real_inner_smul_left]
    unfold F
    ring
  rw [hrem, real_inner_self_eq_norm_mul_norm, Real.norm_of_nonneg (by positivity),
    mul_right_comm ε] at hmv
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  exact le_of_mul_le_mul_right hmv hz

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

private theorem abs_integral_inner_le (F G : Lp E 2 ν) :
    (∫ y, |⟪F y, G y⟫| ∂ν) ≤ ‖F‖ * ‖G‖ := by
  let f := (Lp.memLp F).norm.toLp _
  let g := (Lp.memLp G).norm.toLp _
  have hf : ⇑f =ᵐ[ν] (fun y => ‖F y‖) := MemLp.coeFn_toLp _
  have hg : ⇑g =ᵐ[ν] (fun y => ‖G y‖) := MemLp.coeFn_toLp _
  have hnf : ‖f‖ = ‖F‖ := Lp.norm_eq_norm_of_ae_eq (hf.mono fun y hy => by
    rw [hy, Real.norm_of_nonneg (norm_nonneg _)])
  have hng : ‖g‖ = ‖G‖ := Lp.norm_eq_norm_of_ae_eq (hg.mono fun y hy => by
    rw [hy, Real.norm_of_nonneg (norm_nonneg _)])
  calc
    _ ≤ ⟪f, g⟫ := by
      rw [L2.inner_def]
      apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) F G).abs
        (L2.integrable_inner (𝕜 := ℝ) f g)
      filter_upwards [hf, hg] with y hy hz
      simpa only [hy, hz, Real.inner_apply, mul_comm] using abs_real_inner_le_norm (F y) (G y)
    _ ≤ ‖f‖ * ‖g‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ = _ := by rw [hnf, hng]

private theorem pair_congr {z : Lp E 2 ν} {f : Y → E} (w : Lp E 2 ν)
    (hz : ⇑z =ᵐ[ν] f) :
    (fun y => ⟪z y, w y⟫) =ᵐ[ν] (fun y => ⟪f y, w y⟫) :=
  hz.mono (fun y hy => congrArg (fun x => ⟪x, w y⟫) hy)

private theorem integral_pair {z : Lp E 2 ν} {f : Y → E} (w : Lp E 2 ν)
    (hz : ⇑z =ᵐ[ν] f) : (∫ y, ⟪f y, w y⟫ ∂ν) = ⟪z, w⟫ :=
  (integral_congr_ae (pair_congr w hz)).symm

/-- The a.e. C¹ equations imply a strong derivative in the Hilbert space
provided the derivative is continuous for the L² norm. Both trajectories
are specified by their actual representatives on the time interval. -/
theorem hasDerivWithinAt_L2 {f g : ℝ → Y → E} {U V : ℝ → Lp E 2 ν}
    (hJ : J.OrdConnected) (hU : ∀ t ∈ J, ⇑(U t) =ᵐ[ν] f t)
    (hV : ∀ t ∈ J, ⇑(V t) =ᵐ[ν] g t) (hVc : ContinuousOn V J)
    (hd : ∀ᵐ y ∂ν, ∀ t ∈ J, HasDerivWithinAt (fun r => f r y) (g t y) J t)
    (hc : ∀ᵐ y ∂ν, ContinuousOn (fun t => g t y) J) :
    ∀ t ∈ J, HasDerivWithinAt U (V t) J t := by
  apply strong_of_inner hJ _ hVc
  intro z t ht
  let p := fun r y => ⟪f r y, z y⟫
  let q := fun r y => ⟪g r y, z y⟫
  have hp (r : ℝ) (hr : r ∈ J) : Integrable (p r) ν :=
    (L2.integrable_inner (𝕜 := ℝ) (U r) z).congr (pair_congr z (hU r hr))
  have hq (r : ℝ) (hr : r ∈ J) : Integrable (q r) ν :=
    (L2.integrable_inner (𝕜 := ℝ) (V r) z).congr (pair_congr z (hV r hr))
  have hdp : ∀ᵐ y ∂ν, ∀ r ∈ J, HasDerivWithinAt (fun s => p s y) (q r y) J r := by
    filter_upwards [hd] with y hy
    intro r hr
    simpa only [inner_zero_right, zero_add] using
      (hy r hr).inner ℝ (hasDerivWithinAt_const r J (z y))
  have hcq : ∀ᵐ y ∂ν, ContinuousOn (fun r => q r y) J := by
    filter_upwards [hc] with y hy
    exact hy.inner continuousOn_const
  have hlim : Tendsto (fun r => ∫ y, |q r y - q t y| ∂ν) (𝓝[J] t) (𝓝 0) := by
    have hzero : Tendsto (fun r => ‖V r - V t‖ * ‖z‖) (𝓝[J] t) (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_mul] using
        ((hVc t ht).tendsto.sub_const (V t)).norm.mul_const ‖z‖
    refine squeeze_zero' (Eventually.of_forall fun _ =>
      integral_nonneg (fun _ => abs_nonneg _)) ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with r hr
    apply le_trans _ (abs_integral_inner_le (V r - V t) z)
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hV r hr, hV t ht, Lp.coeFn_sub (V r) (V t)] with y h1 h2 h3
    simp only [q, h3, Pi.sub_apply, h1, h2, inner_sub_left]
  have hh := Exchange.hasDerivWithinAt_integral hJ hp hq hdp hcq ht hlim
  rw [← integral_pair z (hV t ht)]
  exact hh.congr_of_mem (fun r hr => (integral_pair z (hU r hr)).symm) ht

end Damping.Local.Lift
