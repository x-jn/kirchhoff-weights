module

public import Unified.InverseOutputsStart
public import Unified.InverseOutputsHistory
public import Unified.TrialRadii
public import Unified.TrialDecision
public import Unified.RetimingHistory
public import Unified.StageThreshold

@[expose] public section

/-!
# Choosing the signed shot with its complete induction data

The active inputs, boundary targets and physical trajectory all come
from the same point of the box. Both cases return that point and the
entire history for the next stage.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Damping.Sparse (FrequencyBox runTrace)
open Weights.Coupled (itinerary)
open Weights.Phase (PreparedBands)
open Cascade.UniformInverse (Layout)

variable {p K W : ℕ} [NeZero p]
    {a f g β E δ D₀ μ H T d ξ ψ F₀ η θ : ℝ}
    {R A ν D L Λ κₜ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U τ : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {e : ℕ → ℕ}
    {u : Forecast.Start} {j : Loss.Input} {K₁ : Loss.Compact} {f₀ : ℕ} {r : Radii}

local notation "F₁" => periodTable β E a f g b y B false
local notation "G₁" => periodTable β E a f g b y B true
local notation "δ₁" => dragOf β ω γ


section Initial

variable {c : Clock Bool p (0+1)}
    {X₁ : Parameters c.m (Forecast.State Label)}
    {φ : ∀ e : Fin (0+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair}

local notation "box₀" => c.forecastBox u 0 φ a R (μ/4) μ K₁.leading q.J E U K 0
local notation "ref₀" => signedTable c.m b X hf
local notation "map₀" => fun t : (box₀).box => target c β 1 t.val ref₀

theorem Radii.Works.first_shot
    (h : r.Works X b hf R μ A T ν D L Λ κₜ K₁.leading κ ψ q K W U c.short c.long)
    (hfit : r.Fits P b hf μ L δ H T d ξ 1 ψ D K₁.leading Λ q.J ν)
    (hroom : Room X η L) (hν : ν ≤ η)
    (hprofile : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (he : Weights.Phase.outgoing c.short c.long e = c.out)
    (hK : 2 ≤ K) (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hδ : 0 < δ) (hd : d ≤ δ) (hτ : c.Centers P b hf τ)
    (hfreq : FrequencyBox a R β A F₀ H ω γ U c.short c.long)
    (hmodel : c.BoxModel a R (μ/4) β r.B₁ D U K box₀ X₁ ref₀ (closedBall (β,E) (ν/2)))
    (hdrift : EdgeDrift (Clock.forecast (c := c) β X₁)
      (pureWeight c.m a R U c.short c.long c.out) Λ)
    (hm : ∀ t : (box₀).box, ∀ s ≤ c.N, 0 ≤ c.margin β t.val s)
    (hx : c.BoxInputs a R (μ/4) β E δ H T d ξ δ ψ ω δ₁ (localFreq a f g b) U 1 τ
      box₀ (fun e i => signedPath P b hf (c.m.kind e) i.val))
    {runs : (box₀).box → Run}
    (hy : c.Paired a R β H E ω δ₁ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => ξ) (fun t : (box₀).box => t.val) runs)
    (w : ∀ t, Passive.PreparedTrial q a R (μ/4) μ U c.short c.long e K W (0+1)
        (runTrace c β ω γ (runs t)) (c.reduced a R β ω δ₁ (runs t)) (itinerary P b))
    (hw : ∀ t, (w t).t = θ) (hθ : θ ∈ Set.Icc (0:ℝ) κ)
    (hcap : (box₀).Caps F₁ G₁ (fun t => c.bandsAt a R β ω δ₁ e K (runs t)) map₀
      (fun t => c.transfer a R β ω δ₁ (runs t)) (fun t => c.exponentAt a R δ₁ (runs t)))
    (heb : ∀ t, (box₀).EnergyBounds (energyUpdate (box₀).E (c.cost a R δ₁ (runs t)) c.N)) :
    ∃ t : (box₀).box, ∃ z : c.Shot a R β (μ/4) μ E δ T ω δ₁,
      z.z = t.val ∧ z.r = runs t ∧
      c.HistoryData X b hf F₁ G₁ q (itinerary P b) U e K W H d ξ ψ ν D γ z := by
  obtain ⟨hend,hshot⟩ := h.data.first_outputs (c := c) hfit.budget htag hp hK hc
    hδ hd hfit.sources hτ hfit.uniform hfit.room hmodel hdrift hm hx hy w hw hθ
    hfit.radius h.early hfit.domains hroom hν hprofile hfit.small
  exact Clock.HistoryData.of_decision h.data he hfreq hτ hx hy w
    (h.data.shot hfit.budget hfit.positive htag hp he hK hc hδ hd hfit.sources hτ
      hfit.uniform hfit.room hfreq hmodel hdrift hm hx hy w hw hθ hend hshot hcap heb)

end Initial

section Extension

variable {M : ℕ} {c : Clock Bool p (M+1)}
    {X₁ : Parameters c.m (Forecast.State Label)}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair}
    {Y : c.before.Shot a R β (μ/4) μ E δ T ω (dragOf β ω γ)}

local notation "box₀" => c.incumbentBox Y u φ K₁.leading q.J U K
local notation "ref₀" => signedTable c.m b X hf
local notation "map₀" => fun t : (box₀).box => target c β 1 t.val ref₀

theorem Radii.Works.history_shot
    (h : r.Works X b hf R μ A T ν D L Λ κₜ K₁.leading κ ψ q K W U c.short c.long)
    (hfit : r.Fits P b hf μ L δ H T d ξ 1 ψ D K₁.leading Λ q.J ν)
    (hroom : Room X η L) (hν : ν ≤ η)
    (hprofile : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (htag : c.tag = tags (signs P))
    (hK : 2 ≤ K) (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hδ : 0 < δ) (hd : d ≤ δ) (hτ : c.Centers P b hf τ)
    (hfreq : FrequencyBox a R β A F₀ H ω γ U c.short c.long)
    (hmodel : c.BoxModel a R (μ/4) β r.B₁ D U K box₀ X₁ ref₀ (closedBall (β,E) (ν/2)))
    (hdrift : EdgeDrift (Clock.forecast (c := c) β X₁)
      (pureWeight c.m a R U c.short c.long c.out) Λ)
    (hm : ∀ t : (box₀).box, ∀ s ≤ c.N, 0 ≤ c.margin β t.val s)
    (hx : c.BoxInputs a R (μ/4) β E δ H T d ξ δ ψ ω δ₁ (localFreq a f g b) U 1 τ
      box₀ (fun e i => signedPath P b hf (c.m.kind e) i.val))
    {runs : (box₀).box → Run}
    (hy : c.Paired a R β H E ω δ₁ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => ξ) (fun t : (box₀).box => t.val) runs)
    (w : ∀ t, Passive.PreparedTrial q a R (μ/4) μ U c.short c.long e K W (M+1)
        (runTrace c β ω γ (runs t)) (c.reduced a R β ω δ₁ (runs t)) (itinerary P b))
    (hw : ∀ t, (w t).t = θ) (hθ : θ ∈ Set.Icc (0:ℝ) κ)
    (hY : c.before.HistoryData X b hf F₁ G₁ q (itinerary P b) U e K W H d ξ ψ ν D γ Y)
    (hparam : Clock.forecast (c := c) β X₁ =
      c.spliceParam u (c.before.parameters β Y.ε Y.z))
    (hβ : 0 ≤ β)
    (hmom : Loss.Moments a R (μ/4) j.L c.short)
    (hg : Passive.Gains a j.L q.F q.C j.J (K₁.radius a μ) K)
    (hL : 1 ≤ j.L) (hL' : ∀ t, (w t).B ≤ j.L)
    (hdata : ∀ t, c.Measurements u K₁ j a R (μ/4) μ U K f₀
      (runTrace c β ω γ (runs t)) (runTrace c.before β ω γ Y.r))
    (hcap : (box₀).Caps F₁ G₁ (fun t => c.bandsAt a R β ω δ₁ e K (runs t)) map₀
      (fun t => c.transfer a R β ω δ₁ (runs t)) (fun t => c.exponentAt a R δ₁ (runs t)))
    (heb : ∀ t, (box₀).EnergyBounds (energyUpdate (box₀).E (c.cost a R δ₁ (runs t)) c.N)) :
    ∃ t : (box₀).box, ∃ z : c.Shot a R β (μ/4) μ E δ T ω δ₁,
      z.z = t.val ∧ z.r = runs t ∧
      c.HistoryData X b hf F₁ G₁ q (itinerary P b) U e K W H d ξ ψ ν D γ z := by
  have hp : Allowed c.short c.long W c.out := hY.allowed
  have he : Weights.Phase.outgoing c.short c.long e = c.out := hY.clock.symm
  obtain ⟨hend,hshot⟩ := h.data.history_outputs (c := c) hfit.budget htag hp hK hc
    hδ hd hfit.sources hτ hfit.uniform hfit.room hmodel hdrift hm hx hy w hw hθ
    hfit.radius h.early hfit.domains hroom hν hprofile hfit.small
    hY hparam hβ hfit.precision hfit.move h.angle hmom hg hL hL' hdata
  exact Clock.HistoryData.of_decision h.data he hfreq hτ hx hy w
    (h.data.shot hfit.budget hfit.positive htag hp he hK hc hδ hd hfit.sources hτ
      hfit.uniform hfit.room hfreq hmodel hdrift hm hx hy w hw hθ hend hshot hcap heb)

end Extension

end Kirchhoff.Unified.Stage
