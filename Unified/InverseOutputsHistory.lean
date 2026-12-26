module

public import Unified.InverseOutputs
public import Unified.InverseHistory
public import Unified.RetimingHistoryComparison

@[expose] public section

/-! # Active outputs on the forecast of an actual preceding shot -/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Damping.Sparse (FrequencyBox runTrace)
open Weights.Coupled (itinerary)
open Weights.Phase (PreparedBands)
open Cascade.UniformInverse (Layout)

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ₀ D₀ μ H T d ξ ρ m l K₀ ψ F₀ B₁ ρ₁ H₂ θ : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U τ : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {route : HalfStay.Route} {e : ℕ → ℕ}
    {X₁ : Parameters c.m (Forecast.State Label)}
    {u : Forecast.Start} {j : Loss.Input} {K₁ : Loss.Compact} {f₀ : ℕ}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair}
    {Y : c.before.Shot a R β (μ/4) μ E l T ω (dragOf β ω γ)}

local notation "box₀" => c.incumbentBox Y u φ H₀ q.J U K
local notation "ref₀" => signedTable c.m b X hf
local notation "F₁" => periodTable β E a f g b y B false
local notation "G₁" => periodTable β E a f g b y B true
local notation "δ₁" => dragOf β ω γ


variable {η : ℝ}

theorem TrialData.history_outputs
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
    (w : ∀ t, Passive.PreparedTrial q a R (μ/4) μ U c.short c.long e K W (M+1)
        (runTrace c β ω γ (runs t)) (c.reduced a R β ω δ₁ (runs t)) (itinerary P b))
    (hw : ∀ t, (w t).t = θ) (hθ : θ ∈ Set.Icc (0:ℝ) κ)
    (hρ : 0 < ρ₁) (hearly : Early a R μ ρ₁ D H₂ q.J U c.long)
    (hdom : Domains a β E f g b (signedCut P) (signedPath P b hf) ρ₁ H₂)
    (hroom : Room X η L) (hν : ν ≤ η)
    (hprofile : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (hB : B₀ ≤ B₁)
    (hY : c.before.HistoryData X b hf F₁ G₁ q (itinerary P b) U e K W H d ξ ψ ν D γ Y)
    (hparam : Clock.forecast (c := c) β X₁ =
      c.spliceParam u (c.before.parameters β Y.ε Y.z))
    (hβ : 0 ≤ β)
    (ho : Arc.Precision β E H T m ξ B₀ ψ (reserve ρ₁ H₂ q.J))
    (hmove : Arc.moveCost H T m ξ * (energyCap a H₀ μ + 1) ≤ B₁)
    (hangle : AngleReady a R (μ/4) U c.short c.long K W (q.C*q.F) q.B q.c
      (Weights.Phase.boundaryCost q.B q.c μ (μ/4) (q.C*q.F)) 1)
    (hmom : Loss.Moments a R (μ/4) j.L c.short)
    (hg : Passive.Gains a j.L q.F q.C j.J (K₁.radius a μ) K)
    (hL : 1 ≤ j.L) (hL' : ∀ t, (w t).B ≤ j.L)
    (hdata : ∀ t, c.Measurements u K₁ j a R (μ/4) μ U K f₀
      (runTrace c β ω γ (runs t)) (runTrace c.before β ω γ Y.r)) :
    (∀ t : (box₀).box, EndComparisons c.m I F₁ G₁ (box₀).α (box₀).w
      (c.bandsAt a R β ω δ₁ e K (runs t)) (box₀).Y₀ (target c β 1 t.val ref₀) (budget H₂ B₁)) ∧
    (∀ t : (box₀).box, Shots c.m I (EdgeTypes.derivatives P b hf) (box₀).α (box₀).w
      (box₀).Y₀ t.val.1 (c.activeOut (runs t)) H₂ B₁ (threshold H₂ q.J)) := by
  have hz : (fun e : Fin M => (box₀).Y₀ e.castSucc) = Y.z.1 :=
    Clock.prefix_readings Y u φ
  have hsource : ψ ≤ ρ :=
    (le_mul_of_one_le_left hu.radius.pos.le (by linarith only [hβ] : 1 ≤ β+3)).trans hψ
  refine h.outputs hb htag hp hK hc hδ hd hsrc hτ hu hψ hmodel hdrift hm hx hy w hw hθ
    hρ hearly hdom hroom hν hprofile hB ?_ ?_ ?_
  · exact hY.old_comparisons (c := c) hy h.scales.base.apos hc hδ hd hsrc hτ hu hx hsource
      ho hb.nonneg hmove h.scales.trial.ready hmom hL
  · exact hY.alignment (c := c) hz hparam hmodel.earlier.2
  · exact fun t => hY.retention (c := c) hz htag hc (w t) hangle hmom hg hβ (hL' t) (hdata t)

end Kirchhoff.Unified.Stage
