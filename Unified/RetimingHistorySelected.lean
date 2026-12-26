module

public import Unified.RetimingHistoryTransport
public import Unified.ForecastSignedRetiming

@[expose] public section

/-!
# Retaining the preceding history at the selected phase

The selected integer supplies all necessary agreement and width bounds.
The output is indexed by the preceding clock of the new trial, with the
same shot expression as in the selected forecast.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.HistoryData

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Cascade.Trial.Active (Periods)
open Weights.CutReference Weights.Inverse Metric
open Cascade.Directions (Op)
open Weights.Phase (schedule width)
open Select (Selected)

variable {p M K W : ℕ} [NeZero p]
    {a f g β E R α μ l T : ℝ} {ω : Label → ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y₀ : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y₀ T₀} {P : CutAssembly.System a f g β E y₀ T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {F G : Periods (S (p := p) (σ := Bool))} {q : Passive.Constants}
    {route : HalfStay.Route} {U τ : ℕ → ℝ} {e : ℕ → ℕ}
    {H d m ψ ν D κ : ℝ} {γ : ℝ → ℝ}

variable {S₀ H₁ : ℕ → ℝ} {Y : Label → ℕ → Op} {Z : ℕ → Label → ℕ → Op}
    {η x₀ : ℝ} {i : ℕ}

local notation "clk" => signedClock P p M S₀ H₁ (Weights.Phase.outgoing S₀ H₁ e)
local notation "e₁" => schedule S₀ H₁ e M i
local notation "clk₁" => signedClock P p (M+1) S₀ H₁ (Weights.Phase.outgoing S₀ H₁ e₁)

theorem selected {y : (clk).Shot a R β α μ E l T ω (dragOf β ω γ)}
    (h : (clk).HistoryData X b hf F G q route U e K (width K) H d m ψ ν D γ y)
    (hs : Selected route S₀ H₁ e K M Y Z η x₀ i) :
    (clk₁).before.HistoryData X b hf F G q route U e₁ K (width K) H d m ψ ν D γ
      ((selected_clocks P p hs).1.shot y) :=
  h.retime (selected_clocks P p hs).1 (fun j hj => (hs.before j hj).symm) hs.bounded rfl

end Kirchhoff.Unified.Stage.Restore.Clock.HistoryData
