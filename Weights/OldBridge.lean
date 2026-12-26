module

public import Weights.OldPeriod
public import Kirchhoff.Cascade.PassiveBridge

@[expose] public section

/-!
# Actual modal coefficients and the common ellipse

The orbit may be embedded into either adjacent active system, reflected
and read in a different generation unit. Its normalized coefficient and
mean stay fixed. The normalized generator is unchanged when the passive
frequency is expressed in the new time unit.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Modal

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
variable {h : ι → ℝ} {H e : κ → ℝ} {H' e' : κ' → ℝ} {a b T : ℝ}

def modalPeriod (β : ℝ) (h : ι → ℝ) (z : Modal.State ι) (T : ℝ) : Period :=
  Period.ofPhysical (Hill.profile β h z) T

theorem modal_U (β : ℝ) (h : ι → ℝ) (z : Modal.State ι) (ρ : ℝ) (hT : 0 ≤ T) :
    (modalPeriod β h z T).U ρ = passiveTransfer β h z ρ T := by
  rw [modalPeriod, Period.U_physical (Hill.profile_continuous ..)]
  apply ContinuousLinearMap.ext
  intro p
  rw [passiveTransfer_apply, Hill.passiveColumn_eq β h z ρ p hT]
  simpa only [PassiveTransfer.transfer, zero_add, sub_zero] using
    PassiveTransfer.fundamental_pos (Hill.profile_continuous β h z) ρ p hT

theorem lifted_curve (j : ι ↪ κ) (ha : 0 < a)
    (hH : ∀ i, H (j i) = a * h i) (he : ∀ k, e k ^ 2 = 1)
    (β : ℝ) (z : Modal.State ι) (T : ℝ) :
    (modalPeriod β H (reflectPairs e (liftState j z)) (T/a)).curve =
      (modalPeriod β h z T).curve := by
  rw [modalPeriod, Hill.lifted_profile j hH he, Period.retime_curve _ _ ha]
  rfl

theorem lifted_mean (j : ι ↪ κ) (ha : 0 < a)
    (hH : ∀ i, H (j i) = a * h i) (he : ∀ k, e k ^ 2 = 1)
    (β : ℝ) (z : Modal.State ι) (T : ℝ) :
    (modalPeriod β H (reflectPairs e (liftState j z)) (T/a)).meanValue =
      (modalPeriod β h z T).meanValue :=
  congrArg mean (lifted_curve j ha hH he β z T)

theorem lifted_frame (j : ι ↪ κ) (ha : 0 < a)
    (hH : ∀ i, H (j i) = a * h i) (he : ∀ k, e k ^ 2 = 1)
    (β : ℝ) (z : Modal.State ι) (T ρ : ℝ) :
    (modalPeriod β H (reflectPairs e (liftState j z)) (T/a)).B (a*ρ) =
      (modalPeriod β h z T).B ρ := by
  rw [modalPeriod, Hill.lifted_profile j hH he, Period.retime_B _ _ _ ha]
  rfl

theorem shared_mean (j : ι ↪ κ) (k : ι ↪ κ') (ha : 0 < a) (hb : 0 < b)
    (hH : ∀ i, H (j i) = a * h i) (he : ∀ i, e i ^ 2 = 1)
    (hH' : ∀ i, H' (k i) = b * h i) (he' : ∀ i, e' i ^ 2 = 1)
    (β : ℝ) (z : Modal.State ι) (T : ℝ) :
    (modalPeriod β H (reflectPairs e (liftState j z)) (T/a)).meanValue =
      (modalPeriod β H' (reflectPairs e' (liftState k z)) (T/b)).meanValue :=
  (lifted_mean j ha hH he β z T).trans (lifted_mean k hb hH' he' β z T).symm

theorem shared_frame (j : ι ↪ κ) (k : ι ↪ κ') (ha : 0 < a) (hb : 0 < b)
    (hH : ∀ i, H (j i) = a * h i) (he : ∀ i, e i ^ 2 = 1)
    (hH' : ∀ i, H' (k i) = b * h i) (he' : ∀ i, e' i ^ 2 = 1)
    (β : ℝ) (z : Modal.State ι) (T ρ : ℝ) :
    (modalPeriod β H (reflectPairs e (liftState j z)) (T/a)).B (a*ρ) =
      (modalPeriod β H' (reflectPairs e' (liftState k z)) (T/b)).B (b*ρ) :=
  (lifted_frame j ha hH he β z T ρ).trans (lifted_frame k hb hH' he' β z T ρ).symm

end Kirchhoff.Weights.Old
