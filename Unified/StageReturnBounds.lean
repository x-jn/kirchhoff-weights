module

public import Unified.StageLossConstants
public import Unified.StagePassiveAppend

@[expose] public section

/-!
# Choosing the coefficient of the decaying part first

The estimate at a return is proportional to the mark discrepancy,
the trial displacement and the parameter discrepancy. Near the flight
we may use only the common compact bounds. The choice of the leading
coefficient is independent of the energy and active radii.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Extension Real

structure Leading (κ : Compact) (C P η : ℝ) : Prop where
  gain : 1 ≤ C
  separation : 0 ≤ P
  positive : 0 < η
  small : η ≤ 1
  returns : C * P ≤ κ.A
  time : 2*κ.T ≤ κ.A * η
  speed : 2*κ.U ≤ κ.A * η

def modelGap (μ : ℝ) (f j : ℕ) := exp (-μ * (cutDistance f j : ℝ))

def markError (κ : Compact) (q : Input) (a μ P : ℝ) (f : ℕ) (w : ℕ → ℝ) :=
  Stage.envelope P (q.J + P + (κ.radius a μ + 1)) μ f w

variable {κ : Compact} {q : Input} {a μ C P η : ℝ} {f j : ℕ} {w : ℕ → ℝ}

theorem modelGap_pos (μ : ℝ) (f j : ℕ) : 0 < modelGap μ f j := exp_pos _

theorem Leading.near (h : Leading κ C P η) (hw : 0 ≤ w j) (h₀ : η ≤ modelGap μ f j) :
    2*κ.T ≤ Stage.envelope κ.A q.D μ f w j ∧
    2*κ.U ≤ Stage.envelope κ.A q.D μ f w j := by
  have he := (mul_le_mul_of_nonneg_left h₀ κ.hA).trans
    (le_add_of_nonneg_right (mul_nonneg q.hD hw))
  exact ⟨h.time.trans he,h.speed.trans he⟩

theorem Leading.bound (h : Leading κ C P η) (ha : 0 < a) (hμ : 0 < μ)
    (hw : 0 ≤ w j) (hD : C * (q.J + P + (κ.radius a μ + 1)) ≤ q.D) :
    q.J * w j + P * (modelGap μ f j + w j) ≤ markError κ q a μ P f w j ∧
    w j * (κ.radius a μ + 1) ≤ markError κ q a μ P f w j ∧
    w j ≤ Stage.envelope κ.A q.D μ f w j ∧
    C * markError κ q a μ P f w j ≤ Stage.envelope κ.A q.D μ f w j := by
  have hE := κ.radius_pos ha hμ
  have hj := q.hJ
  have hb := mul_nonneg h.separation (modelGap_pos μ f j).le
  have h₁ : q.J * w j + P * (modelGap μ f j + w j) ≤ markError κ q a μ P f w j := by
    rw [show q.J * w j + P * (modelGap μ f j + w j) =
      P * modelGap μ f j + (q.J + P) * w j by ring]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity : 0 ≤ κ.radius a μ + 1)) hw)
  have h₂ : w j * (κ.radius a μ + 1) ≤ markError κ q a μ P f w j := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hj h.separation)) hw).trans
      (le_add_of_nonneg_left hb)
  have h₃ : C * markError κ q a μ P f w j ≤ Stage.envelope κ.A q.D μ f w j := by
    unfold markError Stage.envelope
    rw [mul_add,← mul_assoc,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right h.returns (exp_pos _).le)
      (mul_le_mul_of_nonneg_right hD hw)
  have hw' := (le_mul_of_one_le_right hw (le_add_of_nonneg_left hE.le)).trans h₂
  exact ⟨h₁,h₂,hw'.trans ((le_mul_of_one_le_left (hw.trans hw') h.gain).trans h₃),h₃⟩

theorem leading_choice {U T : ℝ} (hU : 0 ≤ U) (hT : 0 ≤ T)
    (hC : 1 ≤ C) (hP : 0 ≤ P) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ κ : Compact, κ.U = U ∧ κ.T = T ∧ Leading κ C P η := by
  let A := max (C * P) (max (2*T/η) (2*U/η))
  have hA : 0 ≤ A := (mul_nonneg (zero_le_one.trans hC) hP).trans (le_max_left ..)
  refine ⟨⟨U,T,A,hU,hT,hA⟩,rfl,rfl,hC,hP,hη,hη',le_max_left ..,?_,?_⟩
  · exact (div_le_iff₀ hη).mp ((le_max_left ..).trans (le_max_right ..))
  · exact (div_le_iff₀ hη).mp ((le_max_right ..).trans (le_max_right ..))

end Kirchhoff.Unified.Stage.Loss
