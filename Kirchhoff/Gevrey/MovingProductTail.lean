module

public import Kirchhoff.Gevrey.MovingProductCut

@[expose] public section

/-!
# Deep products for hyperbolic and elliptic marks

The stable diagonal component of the signed hyperbolic product vanishes.
For elliptic products one must retain the true accumulated angle. The
difference of the angles on the first fixed number of steps tends to zero,
which allows the rotation correcting the deep part to use the full angle.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingProduct

open Cascade Cascade.Products Cascade.HalfStay Cascade.Directions
open MovingSpectrum Finset Filter
open scoped Topology Classical

variable {ι : Type*} {l : Filter ι} {H : ι → Half} {d : Data} {δ C q : ℝ}

theorem ratio_le (p : HyperbolicBox d.target δ C q)
    (W : ℕ → Op) (hw : ∀ j, ‖W j - d.target‖ ≤ δ) (r n : ℕ) :
    0 ≤ segment (ratio ∘ W) r n ∧ segment (ratio ∘ W) r n ≤ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [segment_succ, pow_succ']
    have hp : 0 ≤ ratio (W (r+n)) := sq_nonneg _
    exact ⟨mul_nonneg hp ih.1, mul_le_mul (p.factor (hw _)) ih.2 ih.1 p.nonneg⟩

theorem angle_segment (W : ℕ → Op) (r n : ℕ) :
    (segment (arg ∘ W) r n).toAdd =
      ∑ j ∈ range n, Elliptic.angle (W (r+j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [segment_succ, sum_range_succ, add_comm (_ : ℝ)]
    change Elliptic.angle (W (r+n)) + (segment (arg ∘ W) r n).toAdd = _
    rw [ih]

/-- Sum of the two angular increments in the decomposition at depth D. -/
theorem angle_split (h : Half) (d : Data) {D : ℕ} (hd : D ≤ h.count) :
    (param arg d (D,h)).toAdd = h.phase d - angleSum h d D := by
  rw [param, angle_segment]
  change (∑ j ∈ range (h.count-D), Elliptic.angle (h.W d (D+j))) =
    (∑ j ∈ range h.count, Elliptic.angle (h.W d j)) - ∑ j ∈ range D, Elliptic.angle (h.W d j)
  rw [eq_sub_iff_add_eq, add_comm, ← sum_range_add, Nat.add_sub_of_le hd]

theorem phase_ref (v : Valid d) (h : Half) :
    (reference d h).phase d = h.count * Elliptic.angle d.U :=
  angle_ref v h h.count

/-- The only discrepancy on an elliptic tail is the angular discrepancy
on the omitted shallow part. -/
theorem rotation_diff (v : Valid d) (hh : ¬ d.hyper) (h : Half) {D : ℕ} (hd : D ≤ h.count) :
    ‖rotation d.target (param arg d (D,h)) -
      adjust d h * rotation d.target (param arg d (D,reference d h))‖ ≤
    (1 + ‖Elliptic.J d.target‖) * |angleSum h d D - D * Elliptic.angle d.U| := by
  have ht : Elliptic.Hyp d.target :=
    ⟨v.target_unit, by rw [v.target_trace]; exact (v.elliptic hh).elliptic⟩
  rw [rotation, rotation, adjust, ite_eq_right hh, ← Elliptic.turn_add
    (ht.J_sq finrank_euclideanSpace_fin), angle_split h d hd,
    angle_split (reference d h) d hd, phase_ref v, angle_ref v, shift]
  apply (Causal.turn_lipschitz ..).trans
  rw [show h.phase d - angleSum h d D -
    (h.phase d - h.count * Elliptic.angle d.U +
      (h.count * Elliptic.angle d.U - D * Elliptic.angle d.U)) =
        D * Elliptic.angle d.U - angleSum h d D by ring, abs_sub_comm]

theorem adjust_bounded {ι' : Type*} (f : Filter ι') (L : ι' → Half) (d : Data) :
    IsBoundedUnder (· ≤ ·) f (norm ∘ (fun z => adjust d (L z))) :=
  ⟨1 + ‖Elliptic.J d.target‖, eventually_map.mpr
    (Eventually.of_forall fun z => adjust_bound d (L z))⟩


namespace Family

variable (h : Family l d H)
include h

theorem param_vanishes (p : HyperbolicBox d.target δ C q) :
    Tendsto (fun z => param ratio d (sampleAt H z)) (deep l) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one p.nonneg p.lt).comp h.tail_count)
  · filter_upwards [(deep_snd l).eventually (h.closeW p.radius)] with z hw
    exact (ratio_le p _ hw z.1 ((H z.2).count-z.1)).1
  · filter_upwards [(deep_snd l).eventually (h.closeW p.radius)] with z hw
    exact (ratio_le p _ hw z.1 ((H z.2).count-z.1)).2

theorem hyperbolic_tail (p : HyperbolicBox d.target δ C q) :
    Tendsto (fun z => tail d (sampleAt H z)) (deep l) (𝓝 (proj d.target)) := by
  have hs := (continuous_split d.target).continuousAt.tendsto.comp (h.param_vanishes p)
  have ht := (h.replacement (hyp_chart p)).add hs
  simpa only [Function.comp_def, split_zero, zero_add, sub_add_cancel] using ht

theorem elliptic_model_diff (hh : ¬ d.hyper) :
    Tendsto (fun z => rotation d.target (param arg d (sampleAt H z)) -
      adjust d (H z.2) * rotation d.target (param arg d (sampleAt (reference d ∘ H) z)))
      (deep l) (𝓝 0) := by
  have ht := h.shallow_angle.abs.const_mul (1 + ‖Elliptic.J d.target‖)
  rw [abs_zero, mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => norm_nonneg _))
    (h.depth_le.mono fun z hz => rotation_diff h.valid hh (H z.2) hz)

theorem tail_diff :
    Tendsto (fun z => tail d (sampleAt H z) -
      adjust d (H z.2) * tail d (sampleAt (reference d ∘ H) z)) (deep l) (𝓝 0) := by
  by_cases hh : d.hyper
  · obtain ⟨δ,C,q,hc⟩ := hyperbolic_box
      (show 2 < |Elliptic.tr d.target| by rw [h.valid.target_trace]; exact hh)
    simpa [adjust, hh] using (h.hyperbolic_tail hc).sub (h.ref.hyperbolic_tail hc)
  obtain ⟨δ,C,hc⟩ := elliptic_box
    (show |Elliptic.tr d.target| < 2 by rw [h.valid.target_trace]; exact (h.valid.elliptic hh).elliptic)
  have he := isBoundedUnder_le_mul_tendsto_zero (adjust_bounded (deep l) (fun z => H z.2) d)
    (h.ref.replacement (ell_chart hc))
  have ht := ((h.replacement (ell_chart hc)).add (h.elliptic_model_diff hh)).sub he
  rw [zero_add, sub_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [mul_sub]
  abel

end Family
end Kirchhoff.Gevrey.MovingProduct
