module

public import Unified.InverseOutputs
public import Unified.InverseOldLines

@[expose] public section

/-! # Active outputs without a preceding shot -/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Damping.Sparse (FrequencyBox runTrace)
open Weights.Coupled (itinerary)
open Weights.Phase (PreparedBands)
open Cascade.UniformInverse (Layout)

variable {p K W : ℕ} [NeZero p] {c : Clock Bool p (0+1)}
    {a f g β E δ₀ D₀ μ H T d ξ ρ m l K₀ ψ F₀ B₁ ρ₁ H₂ θ : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U τ : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {route : HalfStay.Route} {e : ℕ → ℕ}
    {X₁ : Parameters c.m (Forecast.State Label)} {Y : c.State}
    {Z : c.SideValues} {E₀ : Energy c.N}

local notation "box₀" => c.trial a R (μ/4) μ H₀ q.J E U K Y Z E₀
local notation "ref₀" => signedTable c.m b X hf
local notation "F₁" => periodTable β E a f g b y B false
local notation "G₁" => periodTable β E a f g b y B true
local notation "δ₁" => dragOf β ω γ


variable {η : ℝ}

theorem TrialData.first_outputs
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (hb : TrialBudget a μ L ρ₁ C D H₀ Λ H₂ B₁ q.J ν)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (hK : 2 ≤ K)
    (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ b hf)
    (hδ : 0 < δ₀) (hd : d ≤ δ₀) (hsrc : Clock.Sources P b hf ρ) (hτ : c.Centers P b hf τ)
    (hu : Arc.Uniform β E H T m ξ d l K₀ B₀ ψ)
    (hψ : (β+3)*ψ ≤ ρ)
    (hmodel : c.BoxModel a R (μ/4) β B₁ D U K box₀ X₁ ref₀ (closedBall (β,E) (ν/2)))
    (hdrift : EdgeDrift (Clock.forecast (c := c) β X₁)
      (pureWeight c.m a R U c.short c.long c.out) Λ)
    (hm : ∀ t : (box₀).box, ∀ s ≤ c.N, 0 ≤ c.margin β t.val s)
    (hx : c.BoxInputs a R (μ/4) β E m H T d ξ l ψ ω δ₁ (localFreq a f g b) U 1 τ
      box₀ (fun e i => signedPath P b hf (c.m.kind e) i.val))
    {runs : (box₀).box → Run}
    (hy : c.Paired a R β H E ω δ₁ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => ξ) (fun t : (box₀).box => t.val) runs)
    (w : ∀ t, Passive.PreparedTrial q a R (μ/4) μ U c.short c.long e K W (0+1)
        (runTrace c β ω γ (runs t)) (c.reduced a R β ω δ₁ (runs t)) (itinerary P b))
    (hw : ∀ t, (w t).t = θ) (hθ : θ ∈ Set.Icc (0:ℝ) κ)
    (hρ : 0 < ρ₁) (hearly : Early a R μ ρ₁ D H₂ q.J U c.long)
    (hdom : Domains a β E f g b (signedCut P) (signedPath P b hf) ρ₁ H₂)
    (hroom : Room X η L) (hν : ν ≤ η)
    (hprofile : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (hB : B₀ ≤ B₁) :
    (∀ t : (box₀).box, EndComparisons c.m I F₁ G₁ (box₀).α (box₀).w
      (c.bandsAt a R β ω δ₁ e K (runs t)) Y (target c β 1 t.val ref₀) (budget H₂ B₁)) ∧
    (∀ t : (box₀).box, Shots c.m I (EdgeTypes.derivatives P b hf) (box₀).α (box₀).w
      Y t.val.1 (c.activeOut (runs t)) H₂ B₁ (threshold H₂ q.J)) := by
  exact h.outputs hb htag hp hK hc hδ hd hsrc hτ hu hψ hmodel hdrift hm hx hy w hw hθ
    hρ hearly hdom hroom hν hprofile hB (fun _ e he => (Nat.not_lt_zero e.val he).elim)
    (Clock.aligned_empty hmodel.earlier.2) (fun _ i hi => (Nat.not_lt_zero i.markIndex hi).elim)

end Kirchhoff.Unified.Stage
