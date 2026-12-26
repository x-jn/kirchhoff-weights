module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiating spectral integrals on an arbitrary measure space

For scalar observables the continuity of the derivative in L¹ suffices to
exchange differentiation and integration. A pointwise time derivative need
not have a single integrable bound uniform in time. On each compact time
segment we approximate the slope by averages of sampled derivatives. A
clipped absolute value and dominated convergence transfer the uniform L¹
estimate to the limit. This needs neither a product measure nor σ-finiteness.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Damping.Local

namespace Exchange

variable {a b : ℝ}

private def sample (a b : ℝ) (n k : ℕ) : ℝ := a + (k : ℝ) * ((b - a) / n)

private theorem sample_mem (hab : a < b) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    sample a b n k ∈ Icc a b := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (b - a) / (n : ℝ) := div_pos (sub_pos.mpr hab) hn'
  unfold sample
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have he : (n : ℝ) * ((b - a) / n) = b - a := by field_simp
  linarith only [he, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k : ℝ) ≤ n) hp.le]

/-- An average of quantities bounded in absolute value by a common constant. -/
private theorem average_abs_le {n : ℕ} (hn : 0 < n) {r : ℝ} {z : ℕ → ℝ}
    (hz : ∀ k ∈ Finset.range n, |z k| ≤ r) :
    |(∑ k ∈ Finset.range n, z k) / (n : ℝ)| ≤ r := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hz).trans_eq
    (by simp [mul_comm]))

/-- Lagrange's theorem on each equal subinterval identifies the average
of left-endpoint derivatives in the fine-mesh limit. -/
private theorem tendsto_average {f g : ℝ → ℝ} (hab : a < b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, g (sample a b n k)) / (n : ℝ))
      atTop (𝓝 ((f b - f a) / (b - a))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε/2) (by positivity)
  have hmesh : Tendsto (fun n : ℕ => (b - a) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hmesh.eventually (gt_mem_nhds hδ)] with n hn hstep
  let p := sample a b n
  let d := (b - a) / (n : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < d := div_pos (sub_pos.mpr hab) hn'
  have hp : ∀ k ≤ n, p k ∈ Icc a b := fun _ hk => sample_mem hab hn hk
  have hdiff (k : ℕ) : p (k+1) - p k = d := by
    simp only [p, sample, d, Nat.cast_add, Nat.cast_one]
    ring
  have h0 : p 0 = a := by simp [p, sample]
  have hnend : p n = b := by
    dsimp [p, sample]
    rw [mul_div_cancel₀ _ hn'.ne']
    ring
  let q := fun k : ℕ => (f (p (k+1)) - f (p k)) / d
  have hest (k : ℕ) (hk : k ∈ Finset.range n) : |g (p k) - q k| ≤ ε / 2 := by
    have hkn := Finset.mem_range.mp hk
    have hmono : p k < p (k+1) := by linarith only [hd, hdiff k]
    have hsub : Icc (p k) (p (k+1)) ⊆ Icc a b :=
      Icc_subset_Icc (hp k hkn.le).1 (hp _ (Nat.succ_le_of_lt hkn)).2
    obtain ⟨z, hz, hzq⟩ := exists_hasDerivAt_eq_slope f g hmono
      (fun t ht => ((hf t (hsub ht)).mono hsub).continuousWithinAt)
      (fun t ht => ((hf t (hsub (Ioo_subset_Icc_self ht))).mono hsub).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
    rw [hdiff] at hzq
    have hdist : dist (p k) z < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz.1)]
      change d < δ at hstep
      linarith only [hz.2, hdiff k, hstep]
    have he := huc (p k) (hp k hkn.le) z (hsub (Ioo_subset_Icc_self hz)) hdist
    rw [Real.dist_eq] at he
    change |g (p k) - (f (p (k+1)) - f (p k)) / d| ≤ ε / 2
    rw [← hzq]
    exact he.le
  have hsum : (∑ k ∈ Finset.range n, q k) / (n : ℝ) = (f b - f a) / (b - a) := by
    unfold q
    rw [← Finset.sum_div, Finset.sum_range_sub (fun k => f (p k)), h0, hnend,
      div_div, show d * (n : ℝ) = b - a from div_mul_cancel₀ _ hn'.ne']
  rw [Real.dist_eq, ← hsum, ← sub_div, ← Finset.sum_sub_distrib]
  exact lt_of_le_of_lt (average_abs_le hn hest) (by linarith)

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- Fatou's bound in the special case of an integrable limit. -/
private theorem abs_bound_limit {F : ℕ → Y → ℝ} {f : Y → ℝ} {B : ℝ}
    (hf : Integrable f ν) (hF : ∀ᶠ n in atTop, Integrable (F n) ν)
    (hl : ∀ᵐ y ∂ν, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hb : ∀ᶠ n in atTop, ∫ y, |F n y| ∂ν ≤ B) :
    |∫ y, f y ∂ν| ≤ B := by
  let z := fun n y => min |F n y| |f y|
  have hzi : ∀ᶠ n in atTop, Integrable (z n) ν :=
    hF.mono fun _ h => h.abs.inf hf.abs
  have hz : Tendsto (fun n => ∫ y, z n y ∂ν) atTop (𝓝 (∫ y, |f y| ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := z) (fun y => |f y|)
      (hzi.mono fun _ h => h.aestronglyMeasurable) ?_ hf.abs ?_
    · exact Eventually.of_forall fun n => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ z n y from
          le_min (abs_nonneg _) (abs_nonneg _))]
        exact min_le_right _ _
    · filter_upwards [hl] with y hy
      simpa only [min_self] using hy.abs.min (tendsto_const_nhds (x := |f y|))
  have habs : |∫ y, f y ∂ν| ≤ ∫ y, |f y| ∂ν := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f (μ := ν)
  refine habs.trans (le_of_tendsto hz ?_)
  filter_upwards [hF, hzi, hb] with n hn hnz hnb
  exact (integral_mono hnz hn.abs (fun y => min_le_left _ _)).trans hnb

private theorem slope_bound {f g : ℝ → Y → ℝ} {k : Y → ℝ} {J : Set ℝ} {B : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ J)
    (hfa : Integrable (f a) ν) (hfb : Integrable (f b) ν) (hk : Integrable k ν)
    (hg : ∀ t ∈ J, Integrable (g t) ν)
    (hd : ∀ᵐ y ∂ν, ∀ t ∈ J, HasDerivWithinAt (fun s => f s y) (g t y) J t)
    (hc : ∀ᵐ y ∂ν, ContinuousOn (fun t => g t y) J)
    (hbound : ∀ t ∈ Icc a b, ∫ y, |g t y - k y| ∂ν ≤ B) :
    |slope (fun t => ∫ y, f t y ∂ν) a b - ∫ y, k y ∂ν| ≤ B := by
  let z := fun n i y => g (sample a b n i) y - k y
  let F := fun (n : ℕ) y => (∑ i ∈ Finset.range n, z n i y) / (n : ℝ)
  have hzi {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : i ∈ Finset.range n) :
      Integrable (z n i) ν :=
    (hg _ (hsub (sample_mem hab hn (Finset.mem_range.mp hi).le))).sub hk
  have hfi : Integrable (fun y => (f b y - f a y) / (b - a)) ν :=
    (hfb.sub hfa).div_const _
  rw [slope_def_field, ← integral_sub hfb hfa, ← integral_div, ← integral_sub hfi hk]
  refine abs_bound_limit (F := F) (hfi.sub hk) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (integrable_finsetSum _ (hzi hn)).div_const _
  · filter_upwards [hd, hc] with y hyd hyc
    have havg := tendsto_average (f := fun t => f t y) (g := fun t => g t y) hab
      (fun t ht => (hyd t (hsub ht)).mono hsub) (hyc.mono hsub)
    apply (havg.sub_const (k y)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [F, z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn']
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by positivity
    have hf : Integrable (F n) ν := (integrable_finsetSum _ (hzi hn)).div_const _
    have hzi' : ∀ i ∈ Finset.range n, Integrable (fun y => |z n i y|) ν :=
      fun i hi => (hzi hn i hi).abs
    refine (integral_mono hf.abs ((integrable_finsetSum _ hzi').div_const (n : ℝ))
      (fun y => ?_)).trans ?_
    · unfold F
      rw [abs_div, abs_of_pos hn']
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn'.le
    · rw [integral_div, integral_finsetSum _ hzi', div_le_iff₀ hn']
      refine (Finset.sum_le_sum (fun i hi =>
        hbound _ (sample_mem hab hn (Finset.mem_range.mp hi).le))).trans_eq ?_
      simp [mul_comm]

/-- Spectral differentiation under an L¹ continuity hypothesis. No separability
or σ-finiteness assumption is needed on the space of modes. -/
theorem hasDerivWithinAt_integral {f g : ℝ → Y → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected)
    (hf : ∀ t ∈ J, Integrable (f t) ν) (hg : ∀ t ∈ J, Integrable (g t) ν)
    (hd : ∀ᵐ y ∂ν, ∀ t ∈ J, HasDerivWithinAt (fun s => f s y) (g t y) J t)
    (hc : ∀ᵐ y ∂ν, ContinuousOn (fun t => g t y) J)
    {t : ℝ} (ht : t ∈ J)
    (hL : Tendsto (fun s => ∫ y, |g s y - g t y| ∂ν) (𝓝[J] t) (𝓝 0)) :
    HasDerivWithinAt (fun s => ∫ y, f s y ∂ν) (∫ y, g t y ∂ν) J t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL (ε / 2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  rintro s ⟨hs, hne⟩ hst
  change s ≠ t at hne
  have hb : ∀ r ∈ uIcc t s, ∫ y, |g r y - g t y| ∂ν ≤ ε / 2 := by
    intro r hr
    have hrd : dist r t < δ := by
      rw [Real.dist_eq, abs_lt] at hst ⊢
      rcases mem_uIcc.mp hr with h | h <;> constructor <;> linarith
    have hh := H (hJ.uIcc_subset ht hs hr) hrd
    rw [Real.dist_eq, sub_zero] at hh
    exact (le_abs_self _).trans hh.le
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rcases hne.lt_or_gt with h | h
  · rw [slope_comm]
    rw [uIcc_of_ge h.le] at hb
    exact slope_bound h (hJ.out hs ht) (hf s hs) (hf t ht) (hg t ht) hg hd hc hb
  · rw [uIcc_of_le h.le] at hb
    exact slope_bound h (hJ.out ht hs) (hf t ht) (hf s hs) (hg t ht) hg hd hc hb

end Exchange

end Damping.Local
