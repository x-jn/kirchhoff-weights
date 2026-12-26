module

public import Unified.BootstrapMoments
public import Unified.ForecastMass

@[expose] public section

/-!
# Moving the parameters in the trial box

The energy difference has coefficient one. The two mass differences
are small multiples of the temporal weight, even if the trial set
contains arbitrarily many labels.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Forecast Damping.Waits Finset Filter Real

variable {ι : Type*} {I : Finset ι} {l : ι → ℕ} {x y : State ι}
    {α a R β w Z C : ℝ} {U S₀ H₀ : ℕ → ℝ}

def PairsNear (I : Finset ι) (l : ι → ℕ) (α : ℝ) (S₀ : ℕ → ℝ)
    (x y : State ι) (w : ℝ) : Prop :=
  (∀ j, (I.filter (fun i => l i = j)).card ≤ 2) ∧
  ∀ i ∈ I, ‖x.z i‖ ≤ cutoff α S₀ (l i) ∧ ‖y.z i‖ ≤ cutoff α S₀ (l i) ∧
    ‖x.z i - y.z i‖ ≤ √(cutoff α S₀ (l i)) * w

theorem PairsNear.movement (h : PairsNear I l α S₀ x y w)
    (hs : Schedule a R U S₀ H₀) (hα : 0 ≤ α) (hw : 0 ≤ w)
    (f : (ℝ × ℝ) → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖)
    (hlin : ∀ z u, f z - f u = f (z-u)) :
    |component I f x.z - component I f y.z| ≤
      (4 * ∑ j ∈ I.image l, cutoff α S₀ j) * w := by
  have hm : ∀ i ∈ I, l i ∈ I.image l := fun _ hi => mem_image_of_mem _ hi
  unfold component
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i ∈ I, 2 * cutoff α S₀ (l i) * w) ?_ ?_
  · apply sum_le_sum
    intro i hi
    obtain ⟨hx,hy,hd⟩ := h.2 i hi
    have hε : cutoff α S₀ (l i) ≤ 1 := exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα)
          (zero_le_one.trans (hs.Sle _))) (by norm_num))
    have hsqrt := sqrt_le_one.mpr hε
    rw [sq_sub_sq,abs_mul,hlin,two_mul]
    exact mul_le_mul ((abs_add_le ..).trans (add_le_add ((hf _).trans hx) ((hf _).trans hy)))
      ((hf _).trans (hd.trans (mul_le_of_le_one_left hw hsqrt))) (abs_nonneg _)
      (add_nonneg (cutoff_pos ..).le (cutoff_pos ..).le)
  · rw [← sum_fiberwise_of_maps_to' hm (fun j => 2*cutoff α S₀ j*w),
      Finset.mul_sum,Finset.sum_mul]
    apply sum_le_sum
    intro j _
    rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hw
    apply mul_le_mul_of_nonneg_right _ (cutoff_pos ..).le
    have hj : ((I.filter (fun i => l i = j)).card : ℝ) ≤ 2 := by exact_mod_cast h.1 j
    linarith only [hj]

def ShiftReady (a R α β : ℝ) (U S₀ H₀ : ℕ → ℝ) : Prop :=
  Schedule a R U S₀ H₀ ∧ 0 ≤ α ∧ 0 ≤ β ∧
    ∀ A : Finset ℕ, (4*(1+(β+1))) * ∑ j ∈ A, cutoff α S₀ j ≤ 1

theorem shift_ready {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒰 𝒮 ℋ)
    (hα : 0 < α) (hβ : 0 ≤ β) :
    ∀ᶠ R : ℝ in atTop, ShiftReady a R α β (𝒰 R) (𝒮 R) (ℋ R) := by
  have hm := h.small_moment hα 0 one_pos
    (show 0 ≤ 4*(1+(β+1)) by positivity) zero_lt_one
  filter_upwards [h.schedules,hm] with R hR hM
  exact ⟨hR,hα.le,hβ,by simpa only [moment,pow_zero,one_mul,Real.rpow_one] using hM⟩

theorem ShiftReady.mass (h : ShiftReady a R α β U S₀ H₀)
    (hc : ∀ j, (I.filter (fun i => l i = j)).card ≤ 2)
    (hx : ∀ i ∈ I, ‖x.z i‖ ≤ cutoff α S₀ (l i)) :
    component I Prod.fst x.z ≤ 1 := by
  have hm : ∀ i ∈ I, l i ∈ I.image l := fun _ hi => mem_image_of_mem _ hi
  have hβ := h.2.2.1
  refine le_trans (b := ∑ i ∈ I, cutoff α S₀ (l i)) ?_ ?_
  · apply sum_le_sum
    intro i hi
    have hε : cutoff α S₀ (l i) ≤ 1 := exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.2.1)
          (zero_le_one.trans (h.1.Sle _))) (by norm_num))
    exact (sq_le_sq.mpr (((fst_le _).trans (hx _ hi)).trans (le_abs_self _))).trans
      (by rw [sq]; exact mul_le_of_le_one_right (cutoff_pos ..).le hε)
  · refine le_trans ?_ (h.2.2.2 (I.image l))
    rw [← sum_fiberwise_of_maps_to' hm (cutoff α S₀),Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (cutoff_pos ..).le
    have hj : ((I.filter (fun i => l i = j)).card : ℝ) ≤ 2 := by exact_mod_cast hc j
    linarith only [hj,hβ]

theorem ShiftReady.shift (h : ShiftReady a R α β U S₀ H₀)
    (hw : 0 ≤ w) (hE : |x.energy - y.energy| ≤ C*w)
    (hp : PairsNear I l α S₀ x y w) :
    dist (parameter I β x) (parameter I β y) ≤ w * (C+1) := by
  have ha : β + component I Prod.fst x.z ≤ β+1 :=
    add_le_add le_rfl (h.mass hp.1 (fun i hi => (hp.2 i hi).1))
  have hb : β + component I Prod.fst y.z ≤ β+1 :=
    add_le_add le_rfl (h.mass hp.1 (fun i hi => (hp.2 i hi).2.1))
  have hx := hp.movement h.1 h.2.1 hw Prod.fst fst_le (fun _ _ => rfl)
  have hv := hp.movement h.1 h.2.1 hw Prod.snd snd_le (fun _ _ => rfl)
  refine (parameter_change (T := x.energy) (T' := y.energy) h.2.2.1
    (component_nonneg ..) (component_nonneg ..) ha hb hx hv).trans ?_
  linarith only [hE,mul_le_mul_of_nonneg_right (h.2.2.2 (I.image l)) hw]

end Kirchhoff.Unified.Stage.Bootstrap
