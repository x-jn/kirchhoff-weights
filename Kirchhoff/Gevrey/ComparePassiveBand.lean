module

public import Kirchhoff.Gevrey.ComparePassivePath

@[expose] public section

/-!
# Uniform differences on old bands, including the outer seed
-/

noncomputable section
namespace Kirchhoff.Gevrey.ComparePassive

open Cascade Cascade.Trial Aligned Finset
open Cascade.Directions (Plane Pair)

variable {m W L N N' K J : ℕ} {w v v' : ℕ → ℕ} {B : Box} {b C D : ℝ}
  {s u t : Node L w} {i : Mode L}

open Cascade.Products (segment)
open Cascade.Directions (scaled)
open Cascade.Clipping (Close valueError matrixError headingConst)

variable {P : Plan m W L N w v} {Q : Plan m W L N' w v'}
    {X : Row N v} {Y : Row N' v'}

theorem anchor_endpoint (P : Plan m W L N w v)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s)) :
    Endpoint (P.embed (anchor s i)) ∧
    (castMode P i).val ∈ activeAt (edge (P.embed (anchor s i))) ∧
    (castMode P i).val ∉ supportAt (chart (P.embed (anchor s i))) := by
  rw [← anchor_embed P ho hi]
  obtain ⟨he,hx⟩ := anchor_external
    (show (castMode P i).val ∉ activeAt (edge (P.embed s)) from hi)
  exact ⟨he, anchor_mem .., hx⟩

theorem old_products (P : Plan m W L N w v) (hX : Regular B K J b C X)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s)) :
    ∀ u k, u+k ≤ spanLength (bandEnd K s i) (stamp (anchor s i)) →
      ‖segment (scaled
        (inward (X.transfer (castMode P i)) (bandEnd K s i) (stamp (anchor s i)))
        (X.g (P.embed (anchor s i)) (castMode P i))) u k‖ ≤ C := by
  obtain ⟨he,ha,hx⟩ := anchor_endpoint P ho hi
  have h := hX.products _ he _ ha hx
  rwa [old_outer P ho hi, P.past_stamp (before_mark ho hi)] at h

theorem old_transfer (hc : Compare B K C D P Q X Y)
    (hK : 0 < K) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s))
    {k : ℕ} (hl : min (bandEnd K s i) (stamp (anchor s i)) ≤ k)
    (hu : k < max (bandEnd K s i) (stamp (anchor s i))) :
    ‖(X.T k (castMode P i)).toContinuousLinearMap -
      (Y.T k (castMode Q i)).toContinuousLinearMap‖ ≤ C * B.a^K * D := by
  rw [min_comm] at hl
  rw [max_comm] at hu
  have hL := P.size
  unfold cutoff at hL
  have hb : i.val.1 + K + 1 ≤ L := by unfold Old at ho; omega
  have hk := (hu.trans_le (band_window hK hi).2).trans_le
    ((offset_strictMono w).monotone (Nat.mul_le_mul_left 4 hb))
  obtain ⟨u,t,h,rfl⟩ := step_at hk
  obtain ⟨hp,hg⟩ := band_step hK hi h hl hu
  have ht := hc.transfer _ _ h _ ho hp
  rw [← P.clock_stamp, ← Q.clock_stamp,old_clock P ho hi hu.le,old_clock Q ho hi hu.le] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (band_ratio B.ha hg) hC) hD)

theorem old_close (hX : Regular B K J b C X) (hY : Regular B K J b C Y)
    (hc : Compare B K C D P Q X Y) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s)) :
    Close (inward (X.transfer (castMode P i)) (bandEnd K s i) (stamp (anchor s i)))
      (inward (Y.transfer (castMode Q i)) (bandEnd K s i) (stamp (anchor s i)))
      (X.g (P.embed (anchor s i)) (castMode P i)) (Y.g (Q.embed (anchor s i)) (castMode Q i))
      (spanLength (bandEnd K s i) (stamp (anchor s i))) C (2 * (C * B.a^K) * D) (C * D) := by
  have ha := B.ha₀
  obtain ⟨he,hx⟩ := anchor_external hi
  have hw := hc.weight _ he _ ho (anchor_mem ..) hx
  rw [anchor_stamp K hi] at hw
  rw [mul_assoc 2]
  exact Close.of_transfers (hX.divisors _ _) (hY.divisors _ _)
    (old_products P hX ho hi) (old_products Q hY ho hi)
    (fun _ hl hu => old_transfer hc hX.pos hC hD ho hi hl hu) hw (by positivity) (by positivity)

def seedRad (B : Box) (J l : ℕ) :=
  Scale.rad B.a B.shift (B.α / (2 * B.a)) J l

theorem old_seed (P : Plan m W L N w v) (hX : Regular B K J b C X)
    (hC : 0 ≤ C) (hJ : 1 ≤ J)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s)) :
    ‖X.x (P.embed (anchor s i)) (castMode P i)‖ ≤ C * seedRad B J i.val.1 := by
  obtain ⟨he,ha,hx⟩ := anchor_endpoint P ho hi
  apply (hX.endpoint _ he _ ha hx).trans
  rw [depth_endpoint he]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Scale.endpoint_seed B.ha B.hshift B.hratio B.hα hJ _ (hX.waits.lower _)
  have hm := mem_active_generation ha
  rw [castMode_val] at hm
  unfold chart
  split <;> omega

def bandRate (B : Box) (K : ℕ) (b C : ℝ) :=
  valueError b C (2 * (C * B.a^K)) C

def bandCost (B : Box) (K : ℕ) (b C : ℝ) :=
  2 * (C / b + C * spanFactor B K * bandRate B K b C)

theorem bandRate_nonneg (B : Box) (K : ℕ) (hb : 0 < b) (hC : 0 ≤ C) :
    0 ≤ bandRate B K b C := by
  have := B.ha₀
  unfold bandRate valueError headingConst matrixError
  positivity

theorem bandCost_nonneg (B : Box) (K : ℕ) (hb : 0 < b) (hC : 0 ≤ C) :
    0 ≤ bandCost B K b C := by
  have := bandRate_nonneg B K hb hC
  have := spanFactor_pos B K
  unfold bandCost
  positivity

/-- The endpoint perturbation itself is multiplied only by a fixed
constant. All step-by-step errors are multiplied by the small seed size. -/
theorem band_value (hX : Regular B K J b C X) (hY : Regular B K J b C Y)
    (hc : Compare B K C D P Q X Y) (hJ : 1 ≤ J)
    (hb : 0 < b) (hbC : b ≤ C) (hD : 0 ≤ D)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s))
    {r : ℕ} (hr : r ∈ Set.uIcc (stamp (anchor s i)) (bandEnd K s i)) :
    ‖run X P b K s i r - run Y Q b K s i r‖ ≤
      2 * (C / b * D + C * seedRad B J i.val.1 *
        (spanFactor B K * B.H J i.val.1 * (bandRate B K b C * D))) := by
  have hC := hb.le.trans hbC
  obtain ⟨he,hx⟩ := anchor_external hi
  have ha := anchor_mem s i
  have hd := hc.direction _ he i ho ha hx
  have hc' := old_close hX hY hc hC hD ho hi
  have hm := hX.unit (P.embed (anchor s i)) (castMode P i)
  have hv := hc'.propagate_diff hb hbC hm (fun k => hX.det k _) (fun k => hY.det k _) hr
    (X.x (P.embed (anchor s i)) (castMode P i)) (Y.x (Q.embed (anchor s i)) (castMode Q i))
  have hr' : r ≤ max (stamp (anchor s i)) (bandEnd K s i) := by
    rw [Set.mem_uIcc] at hr
    omega
  rw [run, run, old_clock P ho hi hr', old_clock Q ho hi hr', ← hd]
  rw [Clipping.valueError_scale] at hv
  have hv' := bandRate_nonneg B K hb hC
  have hz : 0 < seedRad B J i.val.1 := Scale.rad_pos ..
  apply hv.trans
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hc.endpoint _ he i ho ha hx) (by positivity)) ?_) (by norm_num)
  have hu := span_le P hX.waits hJ hX.pos hi
  exact mul_le_mul (old_seed Q hY hC hJ ho hi)
    (mul_le_mul_of_nonneg_right hu (mul_nonneg hv' hD))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hv' hD)) (by positivity)

theorem band_bound (hX : Regular B K J b C X) (hY : Regular B K J b C Y)
    (hc : Compare B K C D P Q X Y) (hJ : 1 ≤ J)
    (hb : 0 < b) (hbC : b ≤ C) (hD : 0 ≤ D)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s))
    (hs : B.H J i.val.1 * seedRad B J i.val.1 ≤ 1)
    {r : ℕ} (hr : r ∈ Set.uIcc (stamp (anchor s i)) (bandEnd K s i)) :
    ‖run X P b K s i r - run Y Q b K s i r‖ ≤ bandCost B K b C * D := by
  apply (band_value hX hY hc hJ hb hbC hD ho hi hr).trans
  have hC := hb.le.trans hbC
  have := spanFactor_pos B K
  have := bandRate_nonneg B K hb hC
  have hv := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ 2 * C * spanFactor B K * bandRate B K b C * D by positivity)
  unfold bandCost
  linarith only [hv]

#print axioms band_bound

end Kirchhoff.Gevrey.ComparePassive
