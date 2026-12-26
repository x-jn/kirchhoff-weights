module

public import Unified.BootstrapRoles
public import Weights.InverseDomain

@[expose] public section

/-!
# Linearization of the frozen ideal step

The comparison domain is supplied by the signed reference family.
The radius below is chosen before the length of a trial path and
allows use of the nominal derivative on every step.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Cascade.Wiring (external)
open Real Filter

def tolerance (r H L D : ℝ) := min r (threshold H D / H) / (1+L)

variable {r H L D α B : ℝ}

theorem tolerance_pos (hr : 0 < r) (hH : 1 ≤ H) (hL : 0 ≤ L) (hD : 0 < D) :
    0 < tolerance r H L D := by
  have h₁ := threshold_pos hH hD
  have h₂ := zero_lt_one.trans_le hH
  unfold tolerance
  positivity

theorem tolerance_le (hH : 1 ≤ H) (hL : 0 ≤ L) :
    (1+L) * tolerance r H L D ≤ r ∧
    H * ((1+L) * tolerance r H L D) ≤ threshold H D := by
  have hh := zero_lt_one.trans_le hH
  rw [tolerance,mul_div_cancel₀ _ (by positivity : 1+L ≠ 0)]
  exact ⟨min_le_left _ _, (mul_le_mul_of_nonneg_left (min_le_right _ _) hh.le).trans_eq
    (mul_div_cancel₀ _ hh.ne')⟩

variable {J : Type} [Fintype J] {Ξ : Type} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {F : Ξ → Space J → Space J} {M : J → Ξ → Space J → Transfer}
    {jset : Set (Ξ × Space J)} {s : J → ℝ} {u v : Ξ} {x y z : Space J}
    {r₀ : ℝ}

theorem ideal_step
    (hd : ShotDomain jset r H F M s) (hr : 0 < r)
    (hH : 1 ≤ H) (hL : 0 ≤ L) (hD : 0 < D)
    (hs : ∀ j, 0 < s j ∧ s j ≤ 1)
    (hz : (u,z) ∈ jset) (hv : ‖v-u‖ ≤ tolerance r H L D)
    (hx : ∀ j, ‖x j - z j‖ ≤ s j * L * tolerance r H L D)
    (hsize : ∀ j, s j < 1 → ‖x j‖ ≤ H * s j)
    (hy : ∀ j, ‖y j - x j‖ ≤ r₀ * s j * D)
    (hsmall : r₀ * D ≤ tolerance r H L D) :
    LocalComparison (F v) (fderiv ℝ (F u) z) x y z s H (threshold H D) := by
  obtain ⟨h₁,h₂⟩ := tolerance_le (r := r) (D := D) hH hL
  have h₀ := tolerance_pos hr hH hL hD
  have ht : 0 ≤ (1+L) * tolerance r H L D := by positivity
  have hx' : ‖x-z‖ ≤ L * tolerance r H L D := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ L * tolerance r H L D)).mpr
    intro j
    exact (hx j).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hL (hs j).2) h₀.le)
  have hy' : ‖y-x‖ ≤ tolerance r H L D := by
    apply (pi_norm_le_iff_of_nonneg h₀.le).mpr
    intro j
    refine (hy j).trans ?_
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hsmall (hs j).1.le).trans
      (mul_le_of_le_one_right h₀.le (hs j).2)
  refine hd.linearize (zero_le_one.trans hH) le_rfl hz h₁
    (hv.trans (le_mul_of_one_le_left h₀.le (le_add_of_nonneg_right hL)))
    (hx'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h₀.le))
    ((norm_sub_le_norm_sub_add_norm_sub _ x _).trans (by linarith only [hx',hy']))
    ?_ (hd.mixed_self v x y) (by simpa only [add_zero] using h₂)
  intro j hj
  refine ⟨hsize _ hj, (hx j).trans ?_⟩
  rw [mul_assoc,mul_comm (threshold H D)]
  exact mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h₀.le)
    ((le_mul_of_one_le_left ht hH).trans h₂)) (hs j).1.le

end Kirchhoff.Unified.Stage.Bootstrap
