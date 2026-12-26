module

public import Damping.FrictionRegularity
public import Damping.EnergyTime
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Energy loss in the physical time variable

For any strong path the doubled physical energy loses twice the time
integral of the squared velocity norm. This identity uses the positive
mass in the kinetic term and no mass factor in the loss term.
-/

noncomputable section
open Set Kirchhoff Kirchhoff.Dirichlet
open scoped RealInnerProductSpace

namespace Damping.Friction

variable {J : Set ℝ} {ε s t : ℝ} {x y : StringSpace}
  {U V W D B A : ℝ → StringSpace}

def physicalEnergy (ε : ℝ) (V D : ℝ → StringSpace) (t : ℝ) : ℝ :=
  ε * ‖V t‖^2 + ‖D t‖^2 + (‖D t‖^2)^2 / 2

theorem DirichletStrong.pairing (h : DirichletStrong ε J x y U V W D B A)
    (ht : t ∈ J) : ⟪V t,A t⟫ = ⟪D t,B t⟫ := by
  obtain ⟨hu,hv,ha⟩ := h.graphs t ht
  have ha' : Power (1/2 + 1/2) (U t) (A t) := by
    rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num]
    exact ha
  obtain ⟨d,hd,hd'⟩ := (diagonal_add_iff (by norm_num : (0:ℝ) ≤ 1/2)).mp ha'
  rw [hu.singleValued hd,real_inner_comm (A t) (V t)]
  exact hd'.symmetric hv

theorem DirichletStrong.energy_derivative
    (h : DirichletStrong ε J x y U V W D B A) (t : ℝ) (ht : t ∈ J) :
    HasDerivWithinAt (physicalEnergy ε V D) (-2 * ‖V t‖^2) J t := by
  have hq := congrArg (fun z => ⟪V t,z⟫) (h.equation t ht)
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_zero_right,h.pairing ht] at hq
  have hd := (h.dD t ht).norm_sq
  refine ((((h.dV t ht).norm_sq.const_mul ε).add hd).add
    ((hd.pow 2).div_const 2)).congr_deriv ?_
  norm_num
  linarith only [hq]

theorem DirichletStrong.energy_balance
    (h : DirichletStrong ε J x y U V W D B A)
    (hJ : J.OrdConnected) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    physicalEnergy ε V D t + 2 * (∫ r in s..t, ‖V r‖^2) = physicalEnergy ε V D s := by
  have hc : ContinuousOn V J := fun r hr => (h.dV r hr).continuousWithinAt
  have hl := Energy.integrate_derivative (H := fun r => -2 * ‖V r‖^2)
    hJ hs ht hst h.energy_derivative (continuousOn_const.mul (hc.norm.pow 2))
  rw [intervalIntegral.integral_const_mul] at hl
  linarith only [hl]

theorem DirichletStrong.energy_antitone
    (h : DirichletStrong ε J x y U V W D B A) (hJ : J.OrdConnected) :
    AntitoneOn (physicalEnergy ε V D) J := by
  intro s hs t ht hst
  have hp : 0 ≤ ∫ r in s..t, ‖V r‖^2 :=
    intervalIntegral.integral_nonneg hst fun _ _ => sq_nonneg _
  linarith only [hp,h.energy_balance hJ hs ht hst]

end Damping.Friction
