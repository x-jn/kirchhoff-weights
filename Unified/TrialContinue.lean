module

public import Unified.TrialHistory
public import Weights.PhaseShotsSpectrum

@[expose] public section

/-! # Continuation from the signed correction problem -/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Damping.Sparse (FrequencyBox runTrace)
open Weights.Coupled
open Weights.Phase Select


variable {p M K : ℕ} [NeZero p]
    {a f g β E δ₀ D₀ μ H T d ξ ρ m l K₀ ψ F₀ B₁ ρ₁ H₂ θ : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U τ : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {route : HalfStay.Route} {e : ℕ → ℕ}
    {S₀ H₁ : ℕ → ℝ} {idx : Modes}

    {z : Param p} {b₁ : Levels} {δ η Z W J D₁ : ℝ}

local notation "Y" => costFactor a β E A T
local notation "hist" => SignedHistory (R := R) (μ := μ) (l := l) (T := T)
  (S₀ := S₀) (H₁ := H₁) (idx := idx) (γ := γ) X (factors z) hf q U K H d ξ ψ ν D

theorem TrialData.continues
    (h : TrialData X (factors z) hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K (width K) U S₀ H₁)
    (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ (factors z) hf)
    (hE : L ≤ q.E - 1)
    (hk : Known X K z b₁ θ μ δ η (μ/4) D₁ Z R U S₀ H₁ A F₀ W J Y q ρ L γ)
    (hw : ∀ i, |carrier idx i - R * Ω a f g (factors z) i| ≤ D₁)
    (hs : History.Solver X K z b₁ θ δ η Z W (J*J) Y U q (closedBall (β,E) ρ)
      (Forecast.Native.physical n a f g (carrier idx) R) (History.afterShot hist)) :
    History.Continues Bool p X K z b₁ θ μ δ η (μ/4) Z W J Y ρ l T R U S₀ H₁ q γ idx := by
  refine ⟨hist,?_,hs⟩
  intro M e tag u hu
  exact h.adequate hc hE (hk.boxes _ hw M) tag u hu

end Kirchhoff.Unified.Stage
