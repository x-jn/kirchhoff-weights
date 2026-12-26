module

public import Kirchhoff.Gevrey.NecessaryLogDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Integrated lower bound for logarithmic weights

The function (log F)^(1-p) has bounded derivative on a final interval.
At the endpoint p = 1, the same argument controls log log F and
contradicts the divergence of F in finite time.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter Kirchhoff.Gevrey.Scale
open scoped Topology

variable {X : Flow} {T p r : ℝ}

private theorem log_tail (h : X.Valid T) (hg : X.LogControl T p r)
    {c : ℝ} (hc : logCoefficient X.E p r < c) :
    ∃ a < T, Ioo a T ⊆ Ici 0 ∧ ∀ t ∈ Ioo a T, 0 < log (X.F t) ∧
      HasDerivWithinAt (fun y => log (X.F y)) (X.M2 t / X.F t) (Ioo a T) t ∧
      0 ≤ X.M2 t / X.F t ∧ X.M2 t / X.F t ≤ c * (log (X.F t)) ^ p := by
  have hs : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T ∧ 1 < X.F t ∧
      X.M2 t ≤ c * X.F t * (log (X.F t)) ^ p :=
    (eventually_mem_set.mpr (Ico_mem_nhdsLT h.positive)).and
      ((hg.1.eventually (eventually_gt_atTop 1)).and (hg.2 c hc))
  obtain ⟨a, ha, he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  have sub : Ioo a T ⊆ Ici 0 := fun _ ht => (he ht).1.1
  refine ⟨a, ha, sub, fun t ht => ?_⟩
  obtain ⟨ht₀, ht₁, ht₂⟩ := he ht
  have hF := zero_lt_one.trans ht₁
  refine ⟨Real.log_pos ht₁, ((h.F_deriv ht₀).mono sub).log hF.ne',
    div_nonneg (h.nonneg ht₀) hF.le, (div_le_iff₀ hF).mpr ?_⟩
  rw [mul_right_comm]
  exact ht₂

private theorem inverse_log_bound {u v c : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hp : 1 < p) (hg : v ≤ c * u ^ p) :
    ‖v * (-(p-1)) * u ^ (-(p-1) - 1 : ℝ)‖ ≤ c * (p-1) := by
  have hk := sub_pos.mpr hp
  have hpu : 0 < u ^ p := by positivity
  rw [show -(p - 1) - 1 = -p by ring, Real.rpow_neg hu.le,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hv, abs_of_pos hk,
    abs_of_pos (by positivity)]
  calc
    _ ≤ c * u ^ p * (p-1) * (u ^ p)⁻¹ := by gcongr
    _ = _ := by field_simp

private theorem inverse_log (h : X.Valid T) (hg : X.LogControl T p r)
    (hp : 1 < p) {c : ℝ} (hc : logCoefficient X.E p r < c) (hc₀ : 0 < c) :
    ∀ᶠ t in 𝓝[<] T, 1 / (c * (p-1)) ≤ (T-t) * (log (X.F t))^(p-1) := by
  obtain ⟨a, ha, _, he⟩ := log_tail h hg hc
  let f := fun t => (log (X.F t)) ^ (-(p-1))
  let g := fun t => X.M2 t / X.F t * (-(p-1)) * (log (X.F t)) ^ (-(p-1) - 1)
  have der : ∀ t ∈ Ioo a T, HasDerivWithinAt f (g t) (Ioo a T) t :=
    fun _ ht => (he _ ht).2.1.rpow_const (Or.inl (he _ ht).1.ne')
  have bd : ∀ y ∈ Ioo a T, ‖g y‖ ≤ c * (p-1) :=
    fun _ hy => inverse_log_bound (he _ hy).1 (he _ hy).2.2.1 hp (he _ hy).2.2.2
  have hk := sub_pos.mpr hp
  have lim : Tendsto f (𝓝[<] T) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hk).comp (Real.tendsto_log_atTop.comp hg.1)
  have hid : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  have hlim : ‖f t - (0:ℝ)‖ ≤ c * (p-1) * ‖t - T‖ := by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub lim).norm
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hid).norm) ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with y hy
    exact (convex_Ioo a T).norm_image_sub_le_of_norm_hasDerivWithin_le der bd hy ht
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm t T,
    abs_of_pos (sub_pos.mpr ht.2)] at hlim
  have hl := (le_abs_self (f t)).trans hlim
  have hu := (he t ht).1
  unfold f at hl
  rw [Real.rpow_neg hu.le, inv_le_iff_one_le_mul₀ (by positivity)] at hl
  rw [div_le_iff₀ (by positivity), mul_comm _ (c * (p-1)), ← mul_assoc]
  exact hl

/-- Integrated moment lower bound in left-limit form. -/
theorem Valid.log_integral (h : X.Valid T) (hp : 1 < p) (hr : 0 < r) (he : 0 < X.E)
    (hg : X.LogControl T p r) : X.LogIntegral T p r := by
  intro b hb
  let c₀ := logCoefficient X.E p r
  have hc₀ : 0 < c₀ := by unfold c₀ logCoefficient; positivity
  have hk := sub_pos.mpr hp
  have ht : ContinuousAt (fun c : ℝ => 1 / (c * (p-1))) c₀ :=
    continuousAt_const.div (continuousAt_id.mul continuousAt_const) (mul_pos hc₀ hk).ne'
  have hs : ∀ᶠ c in 𝓝[>] c₀, c₀ < c := self_mem_nhdsWithin
  have hbound : b < 1 / (c₀ * (p-1)) := by
    unfold c₀ logCoefficient
    rw [div_mul_eq_mul_div, div_div_eq_mul_div, one_mul]
    exact hb
  obtain ⟨c, hc, hb'⟩ :=
    (hs.and (ht.continuousWithinAt.tendsto.eventually_const_lt hbound)).exists
  filter_upwards [inverse_log h hg hp hc (hc₀.trans hc)] with t ht
  exact hb'.le.trans ht

/-- At the first logarithmic power the Osgood integral diverges,
so unbounded integrated energy at a finite time is impossible. -/
theorem Valid.exclude_one (h : X.Valid T) (hr : 0 < r) (he : 0 < X.E)
    (hg : X.LogControl T 1 r) : False := by
  let c := logCoefficient X.E 1 r + 1
  have hc : logCoefficient X.E 1 r < c := lt_add_one _
  have hc₀ : 0 < c := by unfold c logCoefficient; positivity
  obtain ⟨a, ha, hsub, he⟩ := log_tail h hg hc
  let f := fun t => log (log (X.F t))
  let g := fun t => X.M2 t / X.F t / log (X.F t)
  have der : ∀ t ∈ Ioo a T, HasDerivWithinAt f (g t) (Ioo a T) t :=
    fun _ ht => (he _ ht).2.1.log (he _ ht).1.ne'
  have bd : ∀ y ∈ Ioo a T, ‖g y‖ ≤ c := by
    intro y hy
    obtain ⟨hpos, _, hnn, hub⟩ := he y hy
    rw [Real.rpow_one] at hub
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hpos.le)]
    exact (div_le_iff₀ hpos).mpr hub
  have lim : Tendsto f (𝓝[<] T) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hg.1)
  obtain ⟨t, hat, ht⟩ := exists_between ha
  obtain ⟨y, hy, hlarge⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht)).and
      (lim.eventually (eventually_gt_atTop (c * (T - t) + f t)))).exists
  have hy' : y ∈ Ioo a T := ⟨hat.trans hy.1, hy.2⟩
  have hlim : ‖f y - f t‖ ≤ c * ‖y - t‖ :=
    (convex_Ioo a T).norm_image_sub_le_of_norm_hasDerivWithin_le der bd ⟨hat, ht⟩ hy'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hy.1)] at hlim
  have hle := (le_abs_self _).trans (hlim.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2.le t) hc₀.le))
  exact (not_lt_of_ge (sub_le_iff_le_add.mp hle)) hlarge

#print axioms Valid.log_integral
#print axioms Valid.exclude_one

end Kirchhoff.Necessary.Flow
