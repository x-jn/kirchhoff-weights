module

public import Damping.ArcsDrift

@[expose] public section

/-!
# The parameter in the two readings of a middle

The total energy cancels exactly. Only the symmetric difference of
the two passive sets contributes to the change of stiffness and the
change of the subtracted energy.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Damping.Arcs Finset

def localParameter (β T X V : ℝ) : ℝ × ℝ := (β+X,T-V-potential β X)

variable {β T T' X X' V V' Z D : ℝ}

/-- With no common energy assumption, its change enters with coefficient one. -/
theorem parameter_change (hβ : 0 ≤ β) (hX : 0 ≤ X) (hX' : 0 ≤ X')
    (hz : β+X ≤ Z) (hz' : β+X' ≤ Z)
    (hd : |X-X'| ≤ D) (hv : |V-V'| ≤ D) :
    dist (localParameter β T X V) (localParameter β T' X' V') ≤
      |T-T'| + (1+Z) * D := by
  have hZ : 0 ≤ Z := (add_nonneg hβ hX).trans hz
  have hD := (abs_nonneg _).trans hd
  have hpot : |potential β X - potential β X'| ≤ Z*D := by
    rw [show potential β X - potential β X' = (β+(X+X')/2)*(X-X') by
      unfold potential; ring, abs_mul, abs_of_nonneg (show 0 ≤ β+(X+X')/2 by positivity)]
    exact mul_le_mul (by linarith only [hz,hz']) hd (abs_nonneg _) hZ
  rw [dist_eq_norm]
  apply amp_le
  · change |β+X-(β+X')| ≤ _
    rw [add_sub_add_left_eq_sub]
    exact hd.trans ((le_mul_of_one_le_left hD (le_add_of_nonneg_right hZ)).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  · change |T-V-potential β X-(T'-V'-potential β X')| ≤ _
    rw [sub_sub_sub_comm,sub_sub_sub_comm T V T' V']
    exact (abs_sub _ _).trans ((add_le_add
      ((abs_sub _ _).trans (add_le_add le_rfl hv)) hpot).trans_eq (by ring))

variable {ι : Type*} [DecidableEq ι] {I B C : Finset ι} {x v : ι → ℝ → ℝ}
    {t r : ℝ} {n : ℕ}

omit [DecidableEq ι] in
theorem mass_of_card (h : B.card ≤ n) (hx : ∀ i ∈ B, |x i t| ≤ r) :
    mass B x t ≤ (n:ℝ)*r^2 := by
  calc
    _ ≤ ∑ _i ∈ B, r^2 := by
      apply sum_le_sum
      intro i hi
      exact (sq_le_sq.mpr ((hx i hi).trans (le_abs_self _)))
    _ = (B.card:ℝ)*r^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (sq_nonneg _)

theorem mass_role_change (h : (B \ C).card ≤ n) (h' : (C \ B).card ≤ n)
    (hx : ∀ i ∈ B \ C, |x i t| ≤ r) (hx' : ∀ i ∈ C \ B, |x i t| ≤ r) :
    |mass B x t - mass C x t| ≤ (n:ℝ)*r^2 := by
  have he : mass B x t - mass C x t = mass (B \ C) x t - mass (C \ B) x t := by
    unfold mass
    rw [← sum_inter_add_sum_sdiff B C,← sum_inter_add_sum_sdiff C B,
      inter_comm B C,add_sub_add_left_eq_sub]
  rw [he,abs_sub_le_iff]
  exact ⟨(sub_le_self _ (mass_nonneg ..)).trans (mass_of_card h hx),
    (sub_le_self _ (mass_nonneg ..)).trans (mass_of_card h' hx')⟩

/-- This covers both a single switch and simultaneous changes of role. -/
theorem parameter_switch (I : Finset ι) (hβ : 0 ≤ β) (hz : stiffness B β x t ≤ Z)
    (hz' : stiffness C β x t ≤ Z) (h : (B \ C).card ≤ n) (h' : (C \ B).card ≤ n)
    (hx : ∀ i ∈ B \ C, amp (x i t) (v i t) ≤ r)
    (hx' : ∀ i ∈ C \ B, amp (x i t) (v i t) ≤ r) :
    dist (parameter I B β x v t) (parameter I C β x v t) ≤ (1+Z) * (n*r^2) := by
  have hu := mass_role_change (x := x) (t := t) h h'
    (fun i hi => (le_amp_fst _ _).trans (hx i hi))
    (fun i hi => (le_amp_fst _ _).trans (hx' i hi))
  have hv := mass_role_change (x := v) (t := t) h h'
    (fun i hi => (le_amp_snd _ _).trans (hx i hi))
    (fun i hi => (le_amp_snd _ _).trans (hx' i hi))
  have hp := parameter_change (T := energy I β x v t) (T' := energy I β x v t)
    hβ (mass_nonneg ..) (mass_nonneg ..) hz hz' hu hv
  rw [sub_self,abs_zero,zero_add] at hp
  exact hp

omit [DecidableEq ι] in
theorem parameter_nominal (hβ : 0 ≤ β) (hz : stiffness B β x t ≤ Z)
    (hx : mass B x t ≤ D) (hv : mass B v t ≤ D) (E : ℝ) :
    dist (parameter I B β x v t) (β,E) ≤ |energy I β x v t - E| + (1+Z)*D := by
  have hx' : |mass B x t - 0| ≤ D := by rwa [sub_zero,abs_of_nonneg (mass_nonneg ..)]
  have hv' : |mass B v t - 0| ≤ D := by rwa [sub_zero,abs_of_nonneg (mass_nonneg ..)]
  have hp := parameter_change (T := energy I β x v t) (T' := E)
    hβ (mass_nonneg ..) le_rfl hz
    ((add_le_add le_rfl (mass_nonneg ..)).trans hz) hx' hv'
  rw [show localParameter β E 0 0 = (β,E) by simp [localParameter,potential]] at hp
  exact hp

end Kirchhoff.Unified.Stage.Bootstrap
