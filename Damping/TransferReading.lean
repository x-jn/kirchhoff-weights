module

public import Damping.TransferModal
public import Damping.ArcsDrift

@[expose] public section

/-!
# Estimating the cost of a join by the two readings of one edge

Only the prescribed states enter the passive mass and phase hypotheses.
The attained endpoint is controlled by the differential equation.
The target reading always uses the preceding edge, even when a label
is activated at the very next step.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Arcs
open Finset Real

variable {ι : Type*} {I : Finset ι} {W f : ι → ℝ} {x v : ι → ℝ → ℝ}
variable {t C B M e : ℝ}

theorem moment_le (hC : 0 ≤ C) (he : 0 ≤ e)
    (hf : ∀ i ∈ I, |f i| ≤ C*e*W i)
    (h : ∑ i ∈ I, W i * (x i t ^ 2 + v i t ^ 2) ≤ C) :
    moment I f x v t ≤ C^2*e := by
  calc
    _ ≤ C * e * ∑ i ∈ I, W i * (x i t ^ 2 + v i t ^ 2) := by
      rw [mul_sum]
      exact sum_le_sum fun i hi =>
        (mul_le_mul_of_nonneg_right (hf i hi) (by positivity)).trans_eq (mul_assoc ..)
    _ ≤ C*e*C := mul_le_mul_of_nonneg_left h (mul_nonneg hC he)
    _ = _ := by ring

namespace ModalPath

variable [DecidableEq ι] {P : ModalPath ι} {U E : ℕ → ℝ} {u n : ℕ}

def targetPhase (P : ModalPath ι) (u : ℕ) :=
  ∑ i ∈ P.passive u, P.weight u i * (P.x (u+1) i 0 ^ 2 + P.v (u+1) i 0 ^ 2)

def massRead (P : ModalPath ι) (u : ℕ) :=
  |mass (P.passive u) (P.x (u+1)) 0 - mass (P.passive u) (P.x u) 0|

/-- C controls the frequency box and the weighted passive mass, B is
the local comparison constant of the active flow. -/
structure Read (P : ModalPath ι) (U : ℕ → ℝ) (C B e : ℝ) (u : ℕ) : Prop where
  small : ∀ i ∈ P.passive u, |P.osc U u i| ≤ C * e * P.weight u i
  phase : P.targetPhase u ≤ C
  mass : P.massRead u ≤ e
  active : P.atJoin u ≤ B * e

def price (C B M : ℝ) := (2*C+2*C^2)*B + (1+C^2*M) + 2*C^2

theorem price_nonneg (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M) : 0 ≤ price C B M := by
  unfold price
  positivity

theorem Local.passive_subset (h : P.Local U C n) (hu : u < n) : P.passive u ⊆ P.modes :=
  fun i hi => by rw [h.split _ hu]; exact mem_union_right _ hi

theorem Local.passive_on_arc (h : P.Local U C n) (hu : u < n)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (P.duration u)) :
    ∑ i ∈ P.passive u, P.weight u i * (P.x u i s ^ 2 + P.v u i s ^ 2) ≤ C := by
  have ha := h.arc _ hu
  refine le_trans ?_ (ha.weighted_mass hs)
  exact sum_le_sum_of_subset_of_nonneg (h.passive_subset hu)
    (fun i hi _ => mul_nonneg (ha.weight i hi) (by positivity))

theorem Local.moment_bound (h : P.Local U C n) (hu : u < n) (he : 0 ≤ e)
    (hr : P.Read U C B e u) : P.momentJump U u ≤ 2*C^2 * e := by
  have hC := (h.arc _ hu).toWindow.pos.le
  unfold momentJump
  refine (add_le_add (moment_le hC he hr.small hr.phase)
    (moment_le hC he hr.small (h.passive_on_arc hu (Set.right_mem_Icc.mpr (h.arc _ hu).time)))).trans_eq ?_
  ring

theorem Local.mass_bound (h : P.Local U C n) (hu : u < n) (he : 0 ≤ e)
    (ht : P.duration u ≤ M) (hr : P.Read U C B e u) :
    P.massJump u ≤ (1+C^2*M)*e := by
  have ha := h.arc _ hu
  have hC := ha.toWindow.pos.le
  have hv : |mass (P.passive u) (P.x u) 0 - mass (P.passive u) (P.x u) (P.duration u)| ≤
      C^2 * e * |0-P.duration u| := by
    refine Arcs.increment (convex_Icc _ _) ?_ (Set.left_mem_Icc.mpr ha.time)
      (Set.right_mem_Icc.mpr ha.time)
    intro s hs
    refine ⟨_, ha.sol.massX_hasDerivWithinAt (h.passive_subset hu) hs, ?_⟩
    exact (flux_moment ..).trans (moment_le hC he hr.small (h.passive_on_arc hu hs))
  rw [zero_sub, abs_neg, abs_of_nonneg ha.time] at hv
  have hz := hv.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  unfold massJump
  exact (abs_sub_le _ _ _).trans ((add_le_add hr.mass hz).trans_eq (by ring))

theorem Local.join_bound (h : P.Local U C n) (hu : u < n) (he : 0 ≤ e)
    (ht : P.duration u ≤ M) (hr : P.Read U C B e u) :
    P.jumpBound U C u ≤ price C B M * e := by
  have := (h.arc _ hu).toWindow.pos
  unfold jumpBound
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr.active (by positivity))
    (h.mass_bound hu he ht hr)) (h.moment_bound hu he hr)).trans_eq (by unfold price; ring)

theorem Local.internal_bound (h : P.Local U C n) (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (he : ∀ u < n, 0 ≤ E u) (ht : ∀ u < n, P.duration u ≤ M)
    (hr : ∀ u, u+1 < n → P.Read U C B (E u) u) :
    ∑ u ∈ range n, P.internal U C n u ≤ price C B M * ∑ u ∈ range n, E u := by
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hu' := mem_range.mp hu
  unfold internal
  split
  · next hj => exact h.join_bound hu' (he u hu') (ht u hu') (hr u hj)
  · exact mul_nonneg (price_nonneg hC hB hM) (he u hu')

end ModalPath
end Damping.Transfer
