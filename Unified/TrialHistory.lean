module

public import Unified.TrialClosure
public import Unified.RetimingHistoryCore
public import Weights.PhaseShotsTrial
public import Weights.PhaseShotsKnown

@[expose] public section

/-!
# Returning a physical shot to the phase induction

The same constants and signed witnesses are used at every length.
All information for the next forecast comes from actual trajectories.
The initial state has no fictitious mark or history.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Damping.Sparse (FrequencyBox runTrace)
open Weights.Coupled (itinerary)
open Weights.Phase


variable {p M K : ℕ} [NeZero p]
    {a f g β E δ₀ D₀ μ H T d ξ ρ m l K₀ ψ F₀ B₁ ρ₁ H₂ θ : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U τ : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {route : HalfStay.Route} {e : ℕ → ℕ}
    {S₀ H₁ : ℕ → ℝ} {idx : Modes}

local notation "Hist" => History Bool p a R β (μ/4) μ E l T γ S₀ H₁ idx

def SignedHistory (X : Four n P) (b : Values p)
    (hf : ∀ r, (P r).b.frame = CutFrame.frame r)
    (q : Passive.Constants) (U : ℕ → ℝ) (K : ℕ) (H d ξ ψ ν D : ℝ)
    (M : ℕ) (e : ℕ → ℕ) (tag : ℕ → Bool)
    (u : OrbitShot p a R β (μ/4) μ E l T γ S₀ H₁ idx (M+1) e tag) : Prop :=
  tag = tags (signs P) ∧
    (clockAt p (M+1) S₀ H₁ e tag).HistoryData X b hf
      (periodTable β E a f g b y B false) (periodTable β E a f g b y B true) q
      (itinerary P b) U e K (width K) H d ξ ψ ν D γ u

theorem TrialData.adequate {C₀ : ℝ}
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K (width K) U S₀ H₁)
    (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ b hf)
    (hE : L ≤ q.E - 1)
    (hb : Forecast.EdgeBox a R β A F₀ C₀ U S₀ H₁ (carrier idx) γ M)
    (tag : ℕ → Bool)
    (u : OrbitShot p a R β (μ/4) μ E l T γ S₀ H₁ idx (M+1) e tag)
    (hu : SignedHistory X b hf q U K H d ξ ψ ν D M e tag u) :
    History.Adequate q (costFactor a β E A T) U K (.solved e tag u : Hist (M+1)) := by
  let c := clockAt p (M+1) S₀ H₁ e tag
  obtain ⟨htag,hy⟩ := hu
  obtain ⟨u₀⟩ := hy.prepared
  obtain ⟨hp,hf'⟩ := c.selected_periods htag hc
  have he := (h.at_clock (c := c) htag hy.allowed).2.1
  have ha : μ/4 ≤ μ := by linarith [h.scales.uniform.positive]
  have he' := he.weaken h.scales.trial.const.2.2.2.1 hE ha
  exact History.Adequate.of_controlled u u₀ hy.lines hc.profiles.hyper_left
    hc.profiles.hyper_right hp hf' h.scales.base h.scales.trial.const.1 hy.pureBound
    he' hb h.scales.physical

end Kirchhoff.Unified.Stage
