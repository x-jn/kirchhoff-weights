module

public import Kirchhoff.Gevrey.MovingSpectrumBounds

@[expose] public section

/-!
# Divisors and angle samples on finite lists of periods

Phase comparison and clipping use only the two scalar functions of a
return matrix. They satisfy a uniform estimate even for a comparison of
two samples at different depths in a long half.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.Directions Filter
open scoped Topology

variable {U W V : Op}

/-- This expression is continuous through both repeated-root levels.
It therefore defines the positive divisor on arbitrary trials. -/
theorem abs_root_formula (W : Op) :
    |root W| = (max 2 |Elliptic.tr W| + Real.sqrt ((Elliptic.tr W)^2 - 4)) / 2 := by
  let t := Elliptic.tr W
  have ht : 0 ≤ Real.sqrt (t^2 - 4) := Real.sqrt_nonneg _
  by_cases hp : 2 < t
  · have hw : root W = (t + Real.sqrt (t^2 - 4)) / 2 := by
      simp only [root, t, ite_eq_left (show 2 < Elliptic.tr W from hp)]
    change |root W| = (max 2 |t| + Real.sqrt (t^2 - 4)) / 2
    rw [hw, abs_of_pos (show 0 < (t + Real.sqrt (t^2 - 4)) / 2 by linarith),
      abs_of_pos (show 0 < t by linarith), max_eq_right hp.le]
  by_cases hn : t < -2
  · have hw : root W = (t - Real.sqrt (t^2 - 4)) / 2 := by
      simp only [root, t, ite_eq_right (show ¬2 < Elliptic.tr W from hp),
        ite_eq_left (show Elliptic.tr W < -2 from hn)]
    change |root W| = (max 2 |t| + Real.sqrt (t^2 - 4)) / 2
    rw [hw, abs_of_neg (show (t - Real.sqrt (t^2 - 4)) / 2 < 0 by linarith),
      abs_of_neg (show t < 0 by linarith), max_eq_right (show 2 ≤ -t by linarith)]
    ring
  have ha : |t| ≤ 2 := abs_le.mpr ⟨le_of_not_gt hn,le_of_not_gt hp⟩
  have he : t^2 - 4 ≤ 0 := by nlinarith [sq_abs t, abs_nonneg t]
  change |root W| = (max 2 |t| + Real.sqrt (t^2 - 4)) / 2
  rw [root_one ha, abs_one, max_eq_left ha, Real.sqrt_eq_zero_of_nonpos he]
  norm_num

theorem continuous_abs_root : Continuous (fun W : Op => |root W|) := by
  simp_rw [abs_root_formula]
  exact ((continuous_const.max contDiff_tr.continuous.abs).add
    ((contDiff_tr.continuous.pow 2).sub continuous_const).sqrt).div_const _

theorem continuous_angle : Continuous (Elliptic.angle (E := Plane)) :=
  Real.continuous_arccos.comp (contDiff_tr.continuous.div_const 2)

theorem parameters_smooth (h : |Elliptic.tr U| ≠ 2) :
    ContDiffAt ℝ 1 root U ∧ ContDiffAt ℝ 1 (Elliptic.angle (E := Plane)) U := by
  constructor
  · rcases lt_or_gt_of_ne h with hm | hp
    · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      filter_upwards [contDiff_tr.continuous.continuousAt.abs.eventually (gt_mem_nhds hm)]
        with W hw
      exact root_one hw.le
    · exact contDiffAt_root hp
  · have ht : Elliptic.tr U / 2 ≠ -1 := by
      intro he
      apply h
      rw [show Elliptic.tr U = -2 by linarith, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hs : Elliptic.tr U / 2 ≠ 1 := by
      intro he
      apply h
      rw [show Elliptic.tr U = 2 by linarith, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (Real.contDiffAt_arccos ht hs).comp U (contDiff_tr.contDiffAt.div_const 2)

/-- The same parameters can be used when taking either orientation. -/
structure Control (U : Op) (δ C : ℝ) : Prop where
  radius : 0 < δ
  one : 1 ≤ C
  divisor : ∀ {W V : Op}, ‖W-U‖ ≤ δ → ‖V-U‖ ≤ δ → |root W-root V| ≤ C*‖W-V‖
  angle : ∀ {W V : Op}, ‖W-U‖ ≤ δ → ‖V-U‖ ≤ δ →
    |Elliptic.angle W-Elliptic.angle V| ≤ C*‖W-V‖

theorem parameters_local (h : |Elliptic.tr U| ≠ 2) : ∃ δ C, Control U δ C := by
  have hs := parameters_smooth h
  obtain ⟨K,S,hS,hK⟩ := (hs.1.prodMk hs.2).exists_lipschitzOnWith
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  have hbound {W V : Op} (hw : ‖W-U‖ ≤ δ) (hv : ‖V-U‖ ≤ δ) :
      max |root W - root V| |Elliptic.angle W - Elliptic.angle V| ≤ max 1 (K:ℝ) * ‖W - V‖ := by
    have h₁ : W ∈ S := hsub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw))
    have h₂ : V ∈ S := hsub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hv))
    have he := hK.dist_le_mul W h₁ V h₂
    rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  exact ⟨δ,max 1 (K:ℝ),hδ,le_max_left ..,
    fun {_ _} hw hv => (max_le_iff.mp (hbound hw hv)).1,
    fun {_ _} hw hv => (max_le_iff.mp (hbound hw hv)).2⟩

variable {δ C δ' C' : ℝ}

theorem Control.mono (h : Control U δ C) (hp : 0 < δ') (hδ : δ' ≤ δ) (hC : C ≤ C') :
    Control U δ' C' where
  radius := hp
  one := h.one.trans hC
  divisor := fun {_ _} hw hv =>
    (h.divisor (hw.trans hδ) (hv.trans hδ)).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  angle := fun {_ _} hw hv =>
    (h.angle (hw.trans hδ) (hv.trans hδ)).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

theorem Control.abs_divisor (h : Control U δ C) (hw : ‖W-U‖ ≤ δ) (hv : ‖V-U‖ ≤ δ) :
    ‖|root W|-|root V|‖ ≤ C * ‖W-V‖ := by
  rw [Real.norm_eq_abs]
  exact (abs_abs_sub_abs_le _ _).trans (h.divisor hw hv)

theorem Control.inverse (h : Control U δ C) (hw : ‖W-U‖ ≤ δ) (hv : ‖V-U‖ ≤ δ) :
    |(root W)⁻¹ - (root V)⁻¹| ≤ C * ‖W-V‖ := by
  rw [inv_sub_inv (root_ne_zero W) (root_ne_zero V), abs_div, abs_mul,
    abs_sub_comm (root V) (root W)]
  exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
    (root_ge W) (root_ge V))).trans (h.divisor hw hv)

theorem nonparabolic {d : HalfStay.Data} (h : HalfStay.Valid d) :
    |Elliptic.tr d.target| ≠ 2 := by
  rw [h.target_trace]
  by_cases hh : d.hyper
  · exact ne_of_gt hh
  · exact (h.elliptic hh).elliptic.ne

theorem parameters_eventually (h : |Elliptic.tr U| ≠ 2) :
    ∀ᶠ c : ℝ in atTop, Control U c⁻¹ c := by
  obtain ⟨r,c,hc⟩ := parameters_local h
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop r⁻¹] with B hb hr
  have hp := zero_lt_one.trans_le (hc.one.trans hb)
  exact hc.mono (inv_pos.mpr hp) ((inv_le_comm₀ hp hc.radius).mpr hr) hb

theorem parameters_uniform {p : HalfStay.Route} {K : ℕ} (h : p.Returns K)
    (hs : (p.recorded K).Finite) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧ ∀ d ∈ p.recorded K, Control d.target δ C := by
  have he : ∀ᶠ c : ℝ in atTop, ∀ d ∈ p.recorded K, Control d.target c⁻¹ c :=
    (eventually_all_finite hs).mpr fun d hd => parameters_eventually (nonparabolic (h.mem hd))
  obtain ⟨c,hc,hp⟩ := ((eventually_ge_atTop (1:ℝ)).and he).exists
  exact ⟨c⁻¹,c,inv_pos.mpr (zero_lt_one.trans_le hc),hc,hp⟩

end Kirchhoff.Gevrey.MovingSpectrum
