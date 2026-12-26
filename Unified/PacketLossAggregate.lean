module

public import Unified.StageLossConstants
public import Unified.StageLossTail

@[expose] public section

/-!
# Integration of packet rates at two different stopping times

The weight m counts active labels and sums amplitudes over the old labels.
The extra rate r is used only for the recent labels and the deviations
of the active packets. It pays for the common interval and, if needed,
for the part of the actual arc past the model stop.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Finset Damping.Waits
open Loss (Compact variation)

variable {D D' q e m r m' r' : ℝ} {κ : Compact}
    {f g f' g' : ℝ → ℝ} {ι : Type*} {I : Finset ι}

structure RateBounds (κ : Compact) (q e D D' m r : ℝ) (f g : ℝ → ℝ) : Prop where
  actual : ∀ t ∈ Set.Icc 0 D, |f t| ≤ 4 * q * κ.U^3 * m + r
  model : ∀ t ∈ Set.Icc 0 D', |g t| ≤ 4 * q * κ.U^3 * m
  common : ∀ t, t ∈ Set.Icc 0 D → t ∈ Set.Icc 0 D' →
    |f t - g t| ≤ 16 * q * κ.U^2 * (variation κ.U κ.T * e) * m + r

namespace RateBounds

theorem add (h : RateBounds κ q e D D' m r f g) (k : RateBounds κ q e D D' m' r' f' g') :
    RateBounds κ q e D D' (m+m') (r+r') (f+f') (g+g') := by
  constructor
  · intro t ht
    exact ((abs_add_le ..).trans (add_le_add (h.actual t ht) (k.actual t ht))).trans_eq
      (by ring)
  · intro t ht
    rw [mul_add]
    exact (abs_add_le ..).trans (add_le_add (h.model t ht) (k.model t ht))
  intro t ht ht'
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  exact ((abs_add_le ..).trans (add_le_add (h.common t ht ht') (k.common t ht ht'))).trans_eq
    (by ring)

theorem sum {x y : ι → ℝ} {F G : ι → ℝ → ℝ}
    (h : ∀ i ∈ I, RateBounds κ q e D D' (x i) (y i) (F i) (G i)) :
    RateBounds κ q e D D' (∑ i ∈ I, x i) (∑ i ∈ I, y i)
      (∑ i ∈ I, F i) (∑ i ∈ I, G i) := by
  classical
  induction I using Finset.induction_on with
  | empty => constructor <;> simp
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem integral (h : RateBounds κ q e D D' m r f g)
    (hD : D ∈ Set.Icc 0 κ.T) (hD' : D' ∈ Set.Icc 0 κ.T)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hm : m ≤ 6) (hd : |D-D'| ≤ e)
    (hf : ContinuousOn f (Set.Icc 0 D)) (hg : ContinuousOn g (Set.Icc 0 D')) :
    |(∫ t in (0:ℝ)..D, f t) - ∫ t in (0:ℝ)..D', g t| ≤
      κ.multiplier * q * e + 2 * κ.T * r := by
  have hu := κ.hU
  have ht := κ.hT
  have he := (abs_nonneg _).trans hd
  have hv := Loss.variation_one hu ht
  have hv₀ := zero_le_one.trans hv
  have hs : |D-D'| ≤ κ.T := abs_le.mpr
    ⟨by linarith only [hD.1,hD'.2],by linarith only [hD.2,hD'.1]⟩
  have hc := hd.trans (le_mul_of_one_le_left he hv)
  let Y := 4 * q * κ.U^3 * 6
  let X := 16 * q * κ.U^2 * (variation κ.U κ.T * e) * 6
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hx : 0 ≤ X := by unfold X; positivity
  have hm' : 4 * q * κ.U^3 * m ≤ Y := mul_le_mul_of_nonneg_left hm (by positivity)
  refine (Loss.compare hD hD' (add_nonneg hx hr) hf hg
    (fun t h₁ h₂ => (h.common t h₁ h₂).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hm (by positivity)) _))
    (fun t hh => (h.actual t hh).trans (add_le_add_left hm' _))
    (fun t hh => (h.model t hh).trans (hm'.trans (le_add_of_nonneg_right hr)))).trans ?_
  rw [add_mul Y]
  refine (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hc hy)
    (mul_le_mul_of_nonneg_left hs hr))).trans ?_
  have h₁ := mul_nonneg hx ht
  have h₂ := mul_nonneg hy (mul_nonneg hv₀ he)
  unfold X Y at *
  unfold Compact.multiplier Loss.gain Loss.slope
  linarith only [h₁,h₂]

end RateBounds

end Kirchhoff.Unified.Stage.PacketLoss
