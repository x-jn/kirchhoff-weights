module

public import Kirchhoff.Gevrey.ComparePassiveBand

@[expose] public section

/-!
# The passive part of the uniform two-solution estimate
-/

noncomputable section
namespace Kirchhoff.Gevrey.ComparePassive

open Cascade Cascade.Trial Aligned Finset
open Cascade.Directions (Plane Pair)

variable {m W L N N' K J : ℕ} {w v v' : ℕ → ℕ} {B : Box} {b C D : ℝ}
  {s u t : Node L w} {i : Mode L}

open Filter

variable {P : Plan m W L N w v} {Q : Plan m W L N' w v'}
    {X : Row N v} {Y : Row N' v'}

def factor (B : Box) (K W : ℕ) (b C : ℝ) :=
  C * (bandCost B K b C + C * relativeFactor B + 16 * W * (C * B.a))

/-- An elementary collection of constants. In the absence of a far
interval we may inflate the band bound by the same factor. -/
private theorem collect {z A F S a f r d : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hS : 0 ≤ S) (ha : 1 ≤ a) (hf : 0 ≤ f) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hz : z ≤ A*d ∨ z ≤ a * (A*d + (F*(f*d) + S*r))) :
    z ≤ a * ((A + F + S) * ((1 + f) * d + r)) := by
  have ha' := zero_le_one.trans ha
  have hu : z ≤ a * (A*d + (F*(f*d) + S*r)) := by
    rcases hz with h | h
    · exact h.trans ((le_mul_of_one_le_left (by positivity) ha).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ha'))
    exact h
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ ha'
  rw [add_mul (A+F), add_mul A, add_assoc (A*_)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (by linarith only [mul_nonneg hf hd,hr]) hA)
    (add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hd,hr]) hF)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hS))

/-- All passive entries of an old label. The frequency sum and the
bounded number of inserted returns give two different error terms. -/
theorem old_raw (hX : Regular B K J b C X) (hY : Regular B K J b C Y)
    (hc : Compare B K C D P Q X Y) (hJ : 1 ≤ J) (hb : 0 < b) (hb' : b ≤ 1)
    (hC : 1 ≤ C) (hD : 0 ≤ D)
    (ho : Old K m i.val) (hi : i.val ∉ activeAt (edge s))
    (hs : B.H J i.val.1 * seedRad B J i.val.1 ≤ 1) :
    ‖X.x (P.embed s) (castMode P i) - Y.x (Q.embed s) (castMode Q i)‖ ≤
      factor B K W b C * Real.exp (B.ξ * B.H J i.val.1) *
        ((1 + (J:ℝ)^2 * B.a^i.val.1 * B.rad J i.val.1) * D +
          (B.a^i.val.1 / B.a^(m/4)) * B.rad J i.val.1) := by
  have hC' := zero_le_one.trans hC
  have ha := B.ha₀
  have hr : 0 < B.rad J i.val.1 := Scale.rad_pos ..
  have he : 1 ≤ Real.exp (B.ξ * B.H J i.val.1) :=
    Real.one_le_exp_iff.mpr (mul_nonneg B.hξ.le (Scale.H_nonneg ..))
  rw [factor, mul_right_comm C _ (Real.exp _), mul_assoc (C * Real.exp _)]
  apply collect (bandCost_nonneg B K hb hC')
    (mul_nonneg hC' (relativeFactor_pos B).le) (by positivity)
    (one_le_mul_of_one_le_of_one_le hC he) (by positivity) (by positivity) hD
  rcases classify hX.pos hi with h | h
  · left
    have hv := band_bound hX hY hc hJ hb (hb'.trans hC) hD ho hi hs h
    rwa [run_value P hX ho hi hi rfl,run_value Q hY ho hi hi rfl] at hv
  right
  apply (run_bound hX hY hc hJ hC' hD ho hi h).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (band_bound hX hY hc hJ hb (hb'.trans hC) hD ho hi hs Set.right_mem_uIcc)
  unfold skipCost
  exact le_of_eq (by ring)

/-- The weighted passive error has arbitrarily small influence. This includes
the possible end of one table and both recent bands, since the readout
uses zero for absent labels. -/
theorem eventually_weighted (B : Box) (K : ℕ)
    (hb : 0 < b) (hb' : b ≤ 1) (hC : 1 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {m L N N' : ℕ} {w v v' : ℕ → ℕ}
      (P : Plan m (Causal.budget K) L N w v) (Q : Plan m (Causal.budget K) L N' w v')
      {X : Row N v} {Y : Row N' v'} {D : ℝ},
      0 ≤ D → Regular B K J b C X → Regular B K J b C Y → Compare B K C D P Q X Y →
      ∀ (s : Node L w) (i : Label), i ∉ activeAt (edge s) →
        Real.exp (-(2*B.ξ)*B.H J i.1) * ‖X.read (P.embed s) i - Y.read (Q.embed s) i‖ ≤
          δ * D + δ * B.tol J (m/4) := by
  have hα : 0 < B.α/(2*B.a) := div_pos B.hα (mul_pos (by norm_num) B.ha₀)
  filter_upwards [eventually_ge_atTop (1:ℕ),
    Scale.eventually_H_rad B.ha B.hshift B.hratio hα 0 zero_lt_one,
    Scale.eventually_passive_comparison B.ha B.hshift B.hratio B.hr B.hξ
      (factor B K (Causal.budget K) b C) hδ,
    Scale.eventually_rad_tol B.ha B.hshift B.hratio B.hr (K+3) (half_pos hδ)]
      with J hJ hs hraw hrecent
  intro m L N N' w v v' P Q X Y D hD hX hY hc s i hi
  by_cases ho : Old K m i
  · let k : Mode L := Trial.mode i (Old.le P ho)
    have he : B.H J k.val.1 * seedRad B J k.val.1 ≤ 1 := by
      simpa only [pow_zero,mul_one,seedRad,Box.H] using hs k.val.1
    have hf := old_raw (i:=k) (s:=s) hX hY hc hJ hb hb' hC hD ho hi he
    have hx : X.read (P.embed s) i = X.x (P.embed s) (castMode P k) := read_cast P X _ k
    have hy : Y.read (Q.embed s) i = Y.x (Q.embed s) (castMode Q k) := read_cast Q Y _ k
    rw [hx, hy]
    exact (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans (hraw i.1 (m/4) D hD)
  · have hr := hrecent i.1 (m/4) (by unfold Old at ho; omega)
    have hx := hX.read_cap (P.embed s) (i:=i) hi
    have hy := hY.read_cap (Q.embed s) (i:=i) hi
    have hm : Real.exp (-(2*B.ξ)*B.H J i.1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (by norm_num) B.hξ.le)) (Scale.H_nonneg ..))
    apply (mul_le_of_le_one_left (norm_nonneg _) hm).trans
    apply ((norm_sub_le ..).trans (add_le_add hx hy)).trans
    linarith only [hr, mul_nonneg hδ.le hD]

#print axioms eventually_weighted

end Kirchhoff.Gevrey.ComparePassive
