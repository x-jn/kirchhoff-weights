module

public import Kirchhoff.Cascade.TrialResidual

@[expose] public section

/-!
# Derivative estimates under a change of section coordinates

The enumerations of the retained pairs are linear isometries. Both the
first and second derivative bounds on a physical branch are therefore
also bounds on the same maps in profile coordinates.
-/

noncomputable section

namespace Kirchhoff.Cascade.ReturnResidual

open Filter Modal Modal.Mark Trial Trial.ProfileFlight
open Residual (secondNorm)
open scoped ContDiff Topology

section Isometries

variable {X Y E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (l : X ≃ₗᵢ[ℝ] E) (d : F ≃ₗᵢ[ℝ] Y)

/-- The action on operators of changing both charts. -/
def carry : (E →L[ℝ] F) →L[ℝ] (X →L[ℝ] Y) :=
  (ContinuousLinearMap.compL ℝ X F Y d.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ X E F).flip l.toContinuousLinearEquiv.toContinuousLinearMap)

theorem norm_carry (A : E →L[ℝ] F) : ‖carry l d A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖d (A (l v))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm (l v)

variable {f : E → F} {p : X}

theorem fderiv_carry (hf : DifferentiableAt ℝ f (l p)) :
    fderiv ℝ (fun z => d (f (l z))) p = carry l d (fderiv ℝ f (l p)) :=
  (d.toContinuousLinearEquiv.hasFDerivAt.comp p
    (hf.hasFDerivAt.comp p l.toContinuousLinearEquiv.hasFDerivAt)).fderiv

theorem norm_fderiv_carry (hf : DifferentiableAt ℝ f (l p)) :
    ‖fderiv ℝ (fun z => d (f (l z))) p‖ ≤ ‖fderiv ℝ f (l p)‖ := by
  rw [fderiv_carry l d hf]
  exact norm_carry l d _

theorem secondNorm_carry (hf : ContDiffAt ℝ 2 f (l p)) :
    secondNorm (fun z => d (f (l z))) p ≤ secondNorm f (l p) := by
  have he : fderiv ℝ (fun z => d (f (l z))) =ᶠ[𝓝 p]
      (fun z => carry l d (fderiv ℝ f (l z))) := by
    filter_upwards [l.continuous.continuousAt.eventually (hf.eventually (by decide))]
      with z hz
    exact fderiv_carry l d (hz.differentiableAt (by decide))
  have hd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hdd := (carry l d).hasFDerivAt.comp p
    (hd.hasFDerivAt.comp p l.toContinuousLinearEquiv.hasFDerivAt)
  simp only [Function.comp_def] at hdd
  unfold secondNorm
  rw [he.fderiv_eq, hdd.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (Residual.secondNorm_nonneg f (l p))
  intro v
  refine (norm_carry l d (fderiv ℝ (fderiv ℝ f) (l p) (l v))).trans ?_
  simpa only [LinearIsometryEquiv.norm_map, secondNorm] using
    (fderiv ℝ (fderiv ℝ f) (l p)).le_opNorm (l v)

end Isometries

section Costs

open ShortArcs

variable {β E H D m ν v v' : ℝ}

theorem activeCost_nonneg (hβ : 0 ≤ β) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hD : 0 ≤ D) (hm : 0 < m) : 0 ≤ activeCost β E H D m := by
  have hcap : 0 ≤ ceiling β E := by unfold ceiling; positivity
  have h := gronwallBound_mono (δ := (β + E + 3) / m)
    (K := H * (1 + (β + ceiling β E + 1) + 6 * (ceiling β E + 2) * (ceiling β E + 2)))
    (ε := (1 + H + (β + ceiling β E + 1)) * (ceiling β E + 2))
    (by positivity) (by positivity) (by positivity) hD
  rw [gronwallBound_x0] at h
  exact le_trans (by positivity) h

/-- The common lower velocity is valid in the cost formula for every
branch, even when its own crossing velocity bound is larger. -/
theorem errorCost_antitone (hβ : 0 ≤ β) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hD : 0 ≤ D) (hm : 0 < m) (hν : 0 < ν) (hv : 0 < v) (hvv : v ≤ v') :
    errorCost β E H D m ν v' ≤ errorCost β E H D m ν v := by
  have hC := activeCost_nonneg hβ hE hH hD hm
  have hcap : 0 ≤ ceiling β E := by unfold ceiling; positivity
  have hden : 0 < ν * (v / 2) := by positivity
  have hden' : ν * (v / 2) ≤ ν * (v' / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hν.le
  have hS := sensitivity_nonneg (show 0 ≤ H + 1 by positivity)
    (show 0 ≤ β + ceiling β E + 1 by positivity) hD
  unfold errorCost
  refine max_le_max le_rfl (max_le_max ?_ ?_)
  · unfold hitCost TrialArc.hitFactor stopFactor
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (div_le_div_of_nonneg_left (by positivity) hden hden')) hC
  · unfold matrixCost passiveCost
    refine mul_le_mul_of_nonneg_left (max_le_max le_rfl (max_le_max le_rfl ?_)) hS
    exact div_le_div_of_nonneg_left hC hden hden'

end Costs

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
  {o k : ι} {l : S ≃ Axis o} {a : Parameters ι} {p : Gluing.Chart S}
  {b : Branch o k} {C : ℝ}

/-- Raw derivative estimates in the two ambient energy charts transfer
without loss to any ordering of the retained coordinates. -/
theorem profile_of_direct (d : S ≃ Axis k)
    (hs : (a, coordinates l p) ∈ b.source)
    (hF : secondNorm (b.flight a) (coordinates l p) ≤ C)
    (hT : ∀ i, ‖fderiv ℝ (idealMatrix b a i) (coordinates l p)‖ ≤ C)
    (hT' : ∀ i, secondNorm (idealMatrix b a i) (coordinates l p) ≤ C) :
    ProfileBounds l d b a C p := by
  have hflight : ContDiffAt ℝ 2 (b.flight a) (coordinates l p) :=
    (b.contDiffAt_flight hs).of_le (by simp)
  let I := LinearIsometryEquiv.refl ℝ Transfer
  refine ⟨hs, (secondNorm_carry (coordinates l) (coordinates d).symm hflight).trans hF,
    fun i => ?_, fun i => ?_⟩
  · have h := (contDiffAt_idealMatrix hs (l i)).differentiableAt (by simp)
    exact (norm_fderiv_carry (coordinates l) I h).trans (hT (l i))
  · have h := (contDiffAt_idealMatrix hs (l i)).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
    exact (secondNorm_carry (coordinates l) I h).trans (hT' (l i))


end Kirchhoff.Cascade.ReturnResidual
