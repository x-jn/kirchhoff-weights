module

public import Kirchhoff.Cascade.PassiveTransfer
public import Kirchhoff.Cascade.Neighborhood
public import Kirchhoff.Dynamics.Columns

@[expose] public section

/-!
# Passive propagator on a finite modal arc

The modal tangent columns at an adjoined zero pair give the same
operator as the scalar passive equation. Agreement of the coefficient
on the single arc is sufficient, in either temporal orientation.
-/

noncomputable section

namespace Kirchhoff.Cascade.PassiveTransfer

open Set Modal

variable {ι : Type*} [Fintype ι] {c : ℝ → ℝ} {s t β : ℝ}
    {η : ι → ℝ} {z : State ι}

theorem transfer_eq_passiveTransfer (hc : Continuous c)
    (h : ∀ u ∈ uIcc 0 (t-s), c (s+u) = coeff β (flow β η z u)) (ρ : ℝ) :
    transfer c ρ s t = passiveTransfer β η z ρ (t-s) := by
  let d := fun u => c (s+u)
  have hd : Continuous d := hc.comp (continuous_const.add continuous_id)
  have he : transfer c ρ s t = transfer d ρ 0 (t-s) := by simp [transfer, d]
  rw [he]
  apply ContinuousLinearMap.ext
  intro x
  have hs : Passive.Solves ρ (fun u => coeff β (flow β η z u))
      (fun u => (transfer d ρ 0 u x).1) (fun u => (transfer d ρ 0 u x).2) 0 (t-s) := by
    intro u hu
    dsimp only
    rw [← h u hu]
    exact solves hd ρ 0 x u
  have hh := hs.unique (passiveColumn_solves β η z ρ x 0 (t-s))
    (Factors.profile_continuous β η z).continuousOn
    (by simp [transfer_self hd]) (by simp [transfer_self hd]) (t-s) right_mem_uIcc
  rw [passiveTransfer_apply]
  exact Prod.ext hh.1 hh.2

theorem euclidean_eq_passiveTransfer (hc : Continuous c)
    (h : ∀ u ∈ uIcc 0 (t-s), c (s+u) = coeff β (flow β η z u)) (ρ : ℝ) :
    euclidean c ρ s t = Directions.ofPairOp (passiveTransfer β η z ρ (t-s)) :=
  congrArg Directions.ofPairOp (transfer_eq_passiveTransfer hc h ρ)

theorem ofPairOp_passiveTransfer (β : ℝ) (η : ι → ℝ) (z : State ι) (ρ s t : ℝ) :
    Directions.ofPairOp (passiveTransfer β η (flow β η z s) ρ (t-s)) =
      euclidean (Factors.profile β η z) ρ s t := by
  symm
  apply euclidean_eq_passiveTransfer (Factors.profile_continuous β η z)
  intro u _
  rw [Factors.profile, flow_add]

theorem passiveTransfer_profile (β : ℝ) (η : ι → ℝ) (z : State ι) (ρ t : ℝ) :
    Directions.ofPairOp (passiveTransfer β η z ρ t) =
      euclidean (Factors.profile β η z) ρ 0 t := by
  simpa only [flow_zero, sub_zero] using ofPairOp_passiveTransfer β η z ρ 0 t

end Kirchhoff.Cascade.PassiveTransfer
