module

public import Kirchhoff.Gevrey.DuhamelOrbit

@[expose] public section

/-!
# A stopped step in the two orientations

A matched transfer costs the relative frequency times the coefficient
and time differences. A skipped transfer costs just the relative frequency.
The constants used for both estimates are independent of the band width.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Duhamel

open Set Cascade Trial
open Cascade.Gluing (Pair)
open Cascade.Directions (ofPairOp)
open Cascade.PassiveTransfer (transfer transfer_self)

variable {B : Box} {K : ℕ} {p : Pattern B K} {δ : ℝ}
  {o o' : Orbit p} {s t : Node o.N o.w} {s' t' : Node o'.N o'.w}

def stepCost (B : Box) : ℝ := lip (orbitConstant B) B.D * (3 * B.U / 2)

theorem orbitConstant_pos (B : Box) : 0 < orbitConstant B :=
  Far.Arc.control_pos _ _ _ _

theorem stepCost_nonneg (B : Box) : 0 ≤ stepCost B :=
  mul_nonneg (lip_nonneg (orbitConstant_pos B).le _) (by have := B.hU; positivity)

theorem orbit_duration (h : Step s t) : o.time s ∈ Icc 0 B.D :=
  ⟨(half_pos B.hd).le.trans (o.short.flight s t h).duration.1, (o.short.flight s t h).duration.2⟩

theorem orbit_operator_eq (h : Step s t) (i : Mode o.N) :
    let c := profile B.β B.E o.ω o.σ o.x s
    let A := o.transfer (stamp s) i
    A.toContinuousLinearMap = transfer c (orbitRate o s i.val) 0 (o.time s) ∧
    A.symm.toContinuousLinearMap = transfer c (orbitRate o s i.val) (o.time s) 0 := by
  dsimp only
  rw [o.transfer_step h, operator_eq, inverse_eq, orbit_rate_eq]
  exact ⟨rfl,rfl⟩

theorem orbit_transfer_bound (h : Step s t) (i : Mode o.N) :
    ‖(o.transfer (stamp s) i).toContinuousLinearMap‖ ≤ growth (orbitConstant B) B.D ∧
    ‖(o.transfer (stamp s) i).symm.toContinuousLinearMap‖ ≤ growth (orbitConstant B) B.D := by
  rw [(orbit_operator_eq (o := o) h i).1, (orbit_operator_eq (o := o) h i).2]
  have hc := orbit_control o s
  have h₀ := left_mem_Icc.mpr B.hD.le
  exact ⟨hc.transfer_bound _ h₀ (orbit_duration (o := o) h),
    hc.transfer_bound _ (orbit_duration (o := o) h) h₀⟩

private theorem rate_cost (o : Orbit p) (s : Node o.N o.w) (i : Label) :
    lip (orbitConstant B) B.D * orbitRate o s i ≤ stepCost B * (B.a^i.1 / B.a^(gen s)) := by
  rw [stepCost, mul_assoc]
  exact mul_le_mul_of_nonneg_left (orbit_rate_bounds o s i).2.1
    (lip_nonneg (orbitConstant_pos B).le _)

/-- The normalized duration difference is included in the same coefficient bound. -/
theorem orbit_transfer_diff (h : Step s t) (h' : Step s' t')
    (hR : o.R = o'.R) (he : edge s = edge s') {i : Mode o.N} {j : Mode o'.N}
    (hi : i.val = j.val)
    (hδ : ∀ u ∈ Icc 0 B.D,
      |Modal.coeff B.β (o.arc s u) - Modal.coeff B.β (o'.arc s' u)| +
        |o.time s - o'.time s'| ≤ δ) :
    let P := o.transfer (stamp s) i
    let Q := o'.transfer (stamp s') j
    let C := stepCost B * (B.a^i.val.1 / B.a^(gen s)) * δ
    ‖P.toContinuousLinearMap - Q.toContinuousLinearMap‖ ≤ C ∧
    ‖P.symm.toContinuousLinearMap - Q.symm.toContinuousLinearMap‖ ≤ C := by
  have hc := orbit_control o s
  have hd := orbit_control o' s'
  have hh (u : ℝ) (hu : u ∈ Icc 0 B.D) :
      |profile B.β B.E o.ω o.σ o.x s u - profile B.β B.E o'.ω o'.σ o'.x s' u| ≤
        δ - |o.time s - o'.time s'| := le_sub_iff_add_le.mpr (hδ u hu)
  have h₀ := left_mem_Icc.mpr B.hD.le
  have hδ₀ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hδ 0 h₀)
  have heq : orbitRate o' s' j.val = orbitRate o s i.val := by
    rw [orbitRate, orbitRate, gen, gen, he, hR, hi]
  have hr := (orbit_rate_bounds o s i.val).1.le
  have h₁ := hc.transfer_diff hd hh hr h₀ (orbit_duration (o := o) h) (orbit_duration (o := o') h')
  have h₂ := hc.reverse_diff hd hh hr h₀ (orbit_duration (o := o) h) (orbit_duration (o := o') h')
  rw [sub_add_cancel] at h₁ h₂
  dsimp only
  rw [(orbit_operator_eq (o := o) h i).1, (orbit_operator_eq (o := o') h' j).1, (orbit_operator_eq (o := o) h i).2,
      (orbit_operator_eq (o := o') h' j).2, heq]
  have hu := mul_le_mul_of_nonneg_right (rate_cost o s i.val) hδ₀
  exact ⟨h₁.trans hu, h₂.trans hu⟩

theorem orbit_transfer_near (h : Step s t) (i : Mode o.N) :
    let P := o.transfer (stamp s) i
    let C := stepCost B * B.D * (B.a^i.val.1 / B.a^(gen s))
    ‖P.toContinuousLinearMap - 1‖ ≤ C ∧ ‖P.symm.toContinuousLinearMap - 1‖ ≤ C := by
  have hc := orbit_control o s
  have hr := (orbit_rate_bounds o s i.val).1.le
  have h₀ := left_mem_Icc.mpr B.hD.le
  have ht := orbit_duration (o := o) h
  have hh : ∀ u ∈ Icc 0 B.D,
      |profile B.β B.E o.ω o.σ o.x s u - profile B.β B.E o.ω o.σ o.x s u| ≤ 0 := by simp
  have h₁ := hc.transfer_diff hc hh hr h₀ ht h₀
  have h₂ := hc.reverse_diff hc hh hr h₀ ht h₀
  rw [transfer_self hc.continuous, sub_zero, abs_of_nonneg ht.1, zero_add] at h₁ h₂
  have hp := stepCost_nonneg B
  have ha := B.ha₀
  have hu := mul_le_mul (rate_cost o s i.val) ht.2 ht.1 (by positivity)
  dsimp only
  rw [(orbit_operator_eq (o := o) h i).1, (orbit_operator_eq (o := o) h i).2, mul_right_comm (stepCost B) B.D]
  exact ⟨h₁.trans hu, h₂.trans hu⟩

theorem orbit_slow (h : Step s t) (i : Mode o.N) (z : Pair) {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖o.transfer (stamp s) i z - z‖ ≤
      stepCost B * B.D * (B.a^i.val.1 / B.a^(gen s)) * R := by
  let A := (o.transfer (stamp s) i).toContinuousLinearMap - 1
  have h₁ := (orbit_transfer_near (o := o) h i).1
  exact (A.le_opNorm z).trans (mul_le_mul h₁ hz (norm_nonneg _) ((norm_nonneg _).trans h₁))

/-- On the moving band the loss is bounded by a constant depending on K. -/
theorem orbit_band_diff (h : Step s t) (h' : Step s' t')
    (hR : o.R = o'.R) (he : edge s = edge s') {i : Mode o.N} {j : Mode o'.N}
    (hi : i.val = j.val) (hK : edge s ∈ bands K i.val)
    (hδ : ∀ u ∈ Icc 0 B.D,
      |Modal.coeff B.β (o.arc s u) - Modal.coeff B.β (o'.arc s' u)| +
        |o.time s - o'.time s'| ≤ δ) :
    let P := o.transfer (stamp s) i
    let Q := o'.transfer (stamp s') j
    let C := 2 * stepCost B * B.a^K * δ
    ‖ofPairOp P.toContinuousLinearMap - ofPairOp Q.toContinuousLinearMap‖ ≤ C ∧
    ‖ofPairOp P.symm.toContinuousLinearMap - ofPairOp Q.symm.toContinuousLinearMap‖ ≤ C := by
  have hδ₀ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (hδ 0 (left_mem_Icc.mpr B.hD.le))
  have ha := B.ha₀
  have hq : B.a^i.val.1 / B.a^(gen s) ≤ B.a^K := by
    rw [div_le_iff₀ (by positivity), ← pow_add, add_comm K]
    exact pow_le_pow_right₀ B.ha.le (((mem_bands_iff ..).mp hK).1.1)
  obtain ⟨h₁, h₂⟩ := orbit_transfer_diff (o := o) (o' := o') h h' hR he hi hδ
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (stepCost_nonneg B)) hδ₀
  dsimp only
  rw [mul_assoc 2, mul_assoc 2]
  exact ⟨(euclidean_diff ..).trans (mul_le_mul_of_nonneg_left (h₁.trans hh) (by norm_num)),
    (euclidean_diff ..).trans (mul_le_mul_of_nonneg_left (h₂.trans hh) (by norm_num))⟩

#print axioms orbit_transfer_bound
#print axioms orbit_transfer_diff
#print axioms orbit_band_diff
#print axioms orbit_transfer_near
#print axioms orbit_slow

end Kirchhoff.Gevrey.Duhamel
