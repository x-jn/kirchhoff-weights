module

public import Kirchhoff.Cascade.TrialArcBounds
public import Kirchhoff.Gevrey.ShortFixed

@[expose] public section

/-!
# Uniform estimates from a passive moment

The weighted second moment of the prescribed radii controls all passive
position and velocity sums on the trial arc, independently of the number
of retained labels. No endpoint information is needed.

Adapted from Jianuo Xu, Cascade/TrialArcBounds and ShortArcs,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Gevrey.ShortFixed

open Kirchhoff.Cascade

open Trial ShortArcs Set Modal Filter
open Trial.ArcTable (fixedInput fixedArc)
open Gluing (Pair slot)

variable {N : ℕ} {w : ℕ → ℕ} {D : Data N w Pair} {x : Table N w Pair}
  {s : Node N w} {β E a H T m ν ε U R : ℝ}
  {ω : Mode N → ℝ} {σ : ℕ → ℝ} {η : ↥(activeModes s) → ℝ}

/-- Uniform control of the physical trajectory, including both passive
observables. The full-arc estimates apply to any time in the window. -/
structure Bounds (β E H m T ν ε : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) (η : ↥(activeModes s) → ℝ) : Prop where
  control : Control β E H T ω σ x s
  estimates : Estimates β E H m T ν ε ω σ x s η
  frozen : ∀ t ∈ Icc 0 T,
    |(∑ i ∈ (activeModes s)ᶜ, (fixedArc β E ω σ x s t).1 i ^ 2) - B x| +
    |(∑ i ∈ (activeModes s)ᶜ, (fixedArc β E ω σ x s t).2 i ^ 2) - G x| ≤ ε


/-- A single scalar budget for every subset of retained labels. -/
def RadiusCap (D : Data N w Pair) (a R : ℝ) : Prop :=
  ∀ P : Finset (Mode N), ∑ i ∈ P, a^(2*i.val.1) * D.R i.val.1 ^ 2 ≤ R

theorem radiusCap_of_summable {r : ℕ → ℝ} (ha : 0 < a)
    (hs : Summable (fun l => a^(2*l) * r l ^ 2)) (hd : D.R = r) :
    RadiusCap D a (2 * ∑' l, a^(2*l) * r l ^ 2) := by
  intro P
  rw [hd]
  exact sum_all_labels hs (fun l => by positivity) P

theorem RadiusCap.unweighted (hc : RadiusCap D a R) (ha : 1 ≤ a)
    (P : Finset (Mode N)) : ∑ i ∈ P, D.R i.val.1 ^ 2 ≤ R := by
  refine le_trans (Finset.sum_le_sum ?_) (hc P)
  intro i _
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ha)

private theorem passive_coords (hx : x ∈ D.box) (s : Node N w)
    (i : Mode N) (hi : i ∈ (activeModes s)ᶜ) :
    |(x s i).1| ≤ D.R i.val.1 ∧ |(x s i).2| ≤ D.R i.val.1 := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using
    D.passive hx s i (fun h => Finset.mem_compl.mp hi ((mem_activeModes s i).mpr h))

private theorem abs_sum_sq {ι : Type*} (P : Finset ι) (f : ι → ℝ) :
    |∑ i ∈ P, f i ^ 2| = ∑ i ∈ P, f i ^ 2 :=
  abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem RadiusCap.initial (hc : RadiusCap D a R) (ha : 1 ≤ a)
    (hx : x ∈ D.box) (s : Node N w) :
    |(∑ i ∈ (activeModes s)ᶜ, (x s i).1 ^ 2) - B x| ≤ R ∧
    |(∑ i ∈ (activeModes s)ᶜ, (x s i).2 ^ 2) - G x| ≤ R := by
  simp only [B, G, sub_zero, abs_sum_sq]
  constructor <;> refine le_trans (Finset.sum_le_sum ?_) (hc.unweighted ha _) <;> intro i hi
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (passive_coords hx s i hi).1 2
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (passive_coords hx s i hi).2 2

theorem RadiusCap.weighted (hc : RadiusCap D a R) (ha : 1 ≤ a)
    (ρ : Mode N → ℝ) (P : Finset (Mode N)) (hρ : ∀ i ∈ P, |ρ i| ≤ U * a ^ i.val.1) :
    ∑ i ∈ P, (1 + ρ i ^ 2) * D.R i.val.1 ^ 2 ≤ (1 + U ^ 2) * R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc P) (show 0 ≤ 1 + U ^ 2 by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hρ i hi) 2
  rw [sq_abs, mul_pow] at hs
  rw [← mul_assoc, mul_comm 2 i.val.1, pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hp : 1 ≤ (a^i.val.1)^2 := one_le_pow₀ (one_le_pow₀ ha)
  linarith only [hp, hs]

theorem RadiusCap.initial_W (hc : RadiusCap D a R) (ha : 1 ≤ a)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hx : x ∈ D.box)
    (he : energy β (fixedInput β E x s) ≤ ceiling β E)
    (ρ : Mode N → ℝ) (hρ : ∀ i, |ρ i| ≤ U * a ^ i.val.1) :
    W β ρ (activeModes s)ᶜ (fixedInput β E x s) ≤
      (β + ceiling β E + 2) * ((1 + U ^ 2) * R) := by
  refine le_trans (initial_W_bound (r := fun i => D.R i.val.1) hβ le_rfl he _ _ ?_)
    (mul_le_mul_of_nonneg_left (hc.weighted ha ρ _ (fun i _ => hρ i))
      (by unfold ceiling; positivity))
  intro i hi
  have h := passive_coords hx s i hi
  rw [← fixedInput_slot β E x s i (Finset.mem_compl.mp hi)] at h
  exact h

theorem RadiusCap.flow (hc : RadiusCap D a R) (ha : 1 ≤ a)
    (h : Control β E H T ω σ x s) (hβ : 0 < β) (hx : x ∈ D.box)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |(∑ i ∈ (activeModes s)ᶜ, (fixedArc β E ω σ x s t).1 i ^ 2) - B x| +
    |(∑ i ∈ (activeModes s)ᶜ, (fixedArc β E ω σ x s t).2 i ^ 2) - G x| ≤
      (2 * growth (β / 2) β (ceiling β E) H T)^2 * R := by
  simp only [B, G, sub_zero, abs_sum_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc.unweighted ha (activeModes s)ᶜ)
    (sq_nonneg _))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hp := (h.passive hβ hx (Finset.mem_compl.mp hi) ht).1
  have hq := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [pair_sq, mul_pow] at hq
  exact hq


/-- Numerical budget sufficient for each local fixed-energy trial, using only
the prescribed radii, the actual rates and the ideal section margin. -/
theorem bounds_of_cap (hβ : 0 < β) (hE : 0 ≤ E) (ha : 1 ≤ a)
    (hm : 0 < m) (hν : 0 < ν) (hH : 0 ≤ H)
    (hx : x ∈ D.box) (hc : RadiusCap D a R)
    (hmargin : m^2 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => x s i.val))
    (hε : ε ≤ 1) (hsmall : (β + E + 3) * ε ≤ m ^ 2 / 2)
    (hcap : R ≤ ε) (hflow : (2 * growth (β / 2) β (ceiling β E) H T)^2 * R ≤ ε)
    (hw : (β + ceiling β E + 2) * ((1 + U ^ 2) * R) *
      Real.exp (K (β / 2) (ceiling β E) H * T) < 1)
    (hpos : ∀ i, 0 < rates ω σ s i)
    (hρ : ∀ i : Mode N, |rates ω σ s i| ≤ U * a ^ i.val.1)
    (hrange : ∀ i ∈ activeModes s, ν ≤ rates ω σ s i ∧ |rates ω σ s i| ≤ H)
    (hρη : ∀ i : ↥(activeModes s), |rates ω σ s i.val - η i| ≤ ε) :
    Bounds β E H m T ν ε ω σ x s η := by
  obtain ⟨hpx₀, hpv₀⟩ := hc.initial ha hx s
  have hpx := hpx₀.trans hcap
  have hpv := hpv₀.trans hcap
  have hstart := (restore_bound (activeMark s) (x s) hβ.le hm hmargin
    hε hsmall hpx hpv).1
  have he : energy β (fixedInput β E x s) ≤ ceiling β E := by
    refine (ideal_energy hstart.le).le.trans ?_
    unfold ceiling
    linarith [sq_nonneg β]
  have hi := hc.initial_W ha hβ.le hE hx he _ hρ
  have h : Control β E H T ω σ x s := by
    refine ⟨half_le_self hβ.le, le_rfl, hpos, he, ?_, ?_⟩
    · intro i hii
      exact (hrange i (by simpa using hii)).2
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le) hw
  have hfull := fun t ht => (hc.flow ha h hβ hx (t := t) ht).trans hflow
  refine ⟨h, ⟨activeModes_card s, le_rfl, hβ.le, zero_le_one, hH,
    fun i hi => (hrange i hi).2, hρη, hm, hmargin, hε, hsmall, hpx, hpv, ?_,
    hν, fun k => (hrange k.val k.property).1⟩, hfull⟩
  exact fun t ht => (le_add_of_nonneg_right (abs_nonneg _)).trans (hfull t ht)

#print axioms RadiusCap.flow
#print axioms RadiusCap.initial_W
#print axioms bounds_of_cap

end Kirchhoff.Gevrey.ShortFixed
