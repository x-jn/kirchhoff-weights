module

public import Unified.PacketSampleFlux
public import Unified.PacketSampleTrack
public import Unified.StageReturnBounds

@[expose] public section

/-!
# Fixed constants for the new edge

The velocity and drift bounds are chosen before the waiting lengths
and the two radii in the trial. The decaying part of the envelope
therefore has no dependence on the correction box.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster

open Damping.Arcs (factor)
open Damping.Transfer (sampleTrack)
open Unified.Stage

def newCompact (H T F : ℝ) := max F (max (Damping.Arcs.ceiling H) (factor (Damping.Arcs.ceiling H) T * Damping.Arcs.ceiling H))

def newMultiplier (H T F : ℝ) := max 1 (driftPrice (Damping.Arcs.ceiling H) T F)

def newGain (H T m ν F : ℝ) := sampleTrack (Damping.Arcs.ceiling H) T m ν * newMultiplier H T F

variable {H T m ν F A C J a μ P η : ℝ} {κ : Loss.Compact} {q : Loss.Input}
    {f j : ℕ} {w : ℕ → ℝ}

theorem newCompact_le (h : newCompact H T F ≤ A) :
    F ≤ A ∧ Damping.Arcs.ceiling H ≤ A ∧ factor (Damping.Arcs.ceiling H) T * Damping.Arcs.ceiling H ≤ A :=
  ⟨(le_max_left ..).trans h,(le_max_left ..).trans ((le_max_right ..).trans h),
    (le_max_right ..).trans ((le_max_right ..).trans h)⟩

theorem newMultiplier_one (H T F : ℝ) : 1 ≤ newMultiplier H T F := le_max_left ..

theorem newGain_le (h : newGain H T m ν F ≤ C) (hJ : 0 ≤ J) :
    sampleTrack (Damping.Arcs.ceiling H) T m ν * (newMultiplier H T F * J) ≤ C * J := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hJ

theorem new_drift {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ J) :
    driftPrice (Damping.Arcs.ceiling H) T F * ρ ≤ newMultiplier H T F * J :=
  mul_le_mul (le_max_right ..) hu hρ (zero_le_one.trans (newMultiplier_one ..))

theorem new_gain_bounds (h : Loss.Leading κ C P η)
    (ha : 0 < a) (hμ : 0 < μ) (hw : 0 ≤ w j)
    (hD : C * (q.J + P + (κ.radius a μ + 1)) ≤ q.D)
    (hC : newGain H T m ν F ≤ C) :
    let X := Loss.markError κ q a μ P f w j
    let Y := newMultiplier H T F * X
    w j ≤ X ∧ q.J * w j + P * (Loss.modelGap μ f j + w j) ≤ Y ∧
      w j * (κ.radius a μ + 1) ≤ Y ∧ w j ≤ Y ∧
      sampleTrack (Damping.Arcs.ceiling H) T m ν * Y ≤
        Kirchhoff.Unified.Stage.envelope κ.A q.D μ f w j := by
  obtain ⟨h₁,h₂,_,h₃⟩ := h.bound (f := f) ha hμ hw hD
  have h₄ := (le_mul_of_one_le_right hw
    (le_add_of_nonneg_left (κ.radius_pos ha hμ).le)).trans h₂
  have h₅ := le_mul_of_one_le_left (hw.trans h₄) (newMultiplier_one H T F)
  exact ⟨h₄,h₁.trans h₅,h₂.trans h₅,h₄.trans h₅,(newGain_le hC (hw.trans h₄)).trans h₃⟩

end Kirchhoff.Weights.Cluster
