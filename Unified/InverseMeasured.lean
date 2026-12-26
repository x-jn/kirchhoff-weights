module

public import Unified.InverseDecision
public import Unified.RetimingCapsHistory
public import Unified.RetimingCapsFirst

@[expose] public section

/-!
# The signed correction from measurements on the trial family

The trial trajectory used to solve the active equations is also
used in the passive and energy bounds. For the first correction the
prefix trace has no observations, and its cost is zero.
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
    {j : Loss.Input} {K₁ : Loss.Compact} {f₀ : ℕ} {r : Radii}
    {D₂ P₂ η₂ C₂ J B₂ G₂ c₂ A₂ Z₂ D₃ L₃ ξ₃ m₀ : ℝ} {Q : Set Forecast.Parameter}
    {Φ Ψ : Forecast.Parameter → Forecast.Orbit Label} {v : Forecast.State Label}

local notation "F₁" => periodTable β E a f g b y B false
local notation "G₁" => periodTable β E a f g b y B true
local notation "δ₁" => dragOf β ω γ


section Initial

variable {c : Clock Bool p (0+1)}
    {X₁ : Parameters c.m (Forecast.State Label)}
    {φ : ∀ e : Fin (0+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair}

local notation "start₀" => Select.candidateStart a R β ω γ K 0 Φ Ψ v
local notation "box₀" => c.forecastBox start₀ 0 φ a R (μ/4) μ K₁.leading q.J E U K 0
local notation "ref₀" => signedTable c.m b X hf
local notation "prior₀" => runTrace c.before β ω γ ⟨0,0,0,0⟩

theorem Radii.Works.first_measured
    (h : r.Works X b hf R μ A T ν D L Λ κₜ K₁.leading κ ψ q K W U c.short c.long)
    (hfit : r.Fits P b hf μ L δ H T d ξ 1 ψ D K₁.leading Λ J ν)
    (hprimary : Loss.Primary K₁ a H T m₀ ξ D₂ P₂ η₂ C₂)
    (hsecondary : Loss.Secondary K₁ j q a H T m₀ ξ P₂ C₂ μ J L B₂ G₂ c₂ A₂ Z₂ K)
    (henergy : EnergyReady a R (μ/4) U c.short c.long K W (K₁.secondary j a μ) K₁.recent)
    (hmom : Loss.Moments a R (μ/4) j.L c.short)
    (hroom : Room X η L) (hν : ν ≤ η)
    (hprofile : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (he : Weights.Phase.outgoing c.short c.long e = c.out)
    (hK : 2 ≤ K) (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hδ : 0 < δ) (hd : d ≤ δ) (hτ : c.Centers P b hf τ)
    (hfreq : FrequencyBox a R β A F₀ H ω γ U c.short c.long)
    (hpred : Forecast.Model a R (μ/4) β E D₃ L₃ ξ₃ U c.short c.long ω γ K W 0 Q Φ Ψ v)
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
    (hdata : ∀ t, c.Measurements start₀ K₁ j a R (μ/4) μ U K f₀
      (runTrace c β ω γ (runs t)) prior₀) :
    ∃ t : (box₀).box, ∃ z : c.Shot a R β (μ/4) μ E δ T ω δ₁,
      z.z = t.val ∧ z.r = runs t ∧
      c.HistoryData X b hf F₁ G₁ q (itinerary P b) U e K W H d ξ ψ ν D γ z := by

  obtain ⟨hcap,heb⟩ := h.data.first_caps (c := c) (φ := φ) hprimary hsecondary
    henergy hmom htag hp hc hfreq hpred hmodel hy w he hdata
  rw [← hsecondary.active] at hfit
  exact h.first_shot (c := c) (u := start₀) (φ := φ) hfit hroom hν hprofile htag hp he hK hc hδ hd hτ
    hfreq hmodel hdrift hm hx hy w hw hθ hcap heb

end Initial

section Extension

variable {M : ℕ} {c : Clock Bool p (M+1)}
    {X₁ : Parameters c.m (Forecast.State Label)}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair}
    {Y : c.before.Shot a R β (μ/4) μ E δ T ω (dragOf β ω γ)}

local notation "start₀" => Select.candidateStart a R β ω γ K M Φ Ψ v
local notation "box₀" => c.incumbentBox Y start₀ φ K₁.leading q.J U K
local notation "ref₀" => signedTable c.m b X hf
local notation "prior₀" => runTrace c.before β ω γ Y.r

theorem Radii.Works.history_measured
    (h : r.Works X b hf R μ A T ν D L Λ κₜ K₁.leading κ ψ q K W U c.short c.long)
    (hfit : r.Fits P b hf μ L δ H T d ξ 1 ψ D K₁.leading Λ J ν)
    (hprimary : Loss.Primary K₁ a H T m₀ ξ D₂ P₂ η₂ C₂)
    (hsecondary : Loss.Secondary K₁ j q a H T m₀ ξ P₂ C₂ μ J L B₂ G₂ c₂ A₂ Z₂ K)
    (henergy : EnergyReady a R (μ/4) U c.short c.long K W (K₁.secondary j a μ) K₁.recent)
    (hmom : Loss.Moments a R (μ/4) j.L c.short)
    (hroom : Room X η L) (hν : ν ≤ η)
    (hprofile : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (htag : c.tag = tags (signs P))
    (hK : 2 ≤ K) (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hδ : 0 < δ) (hd : d ≤ δ) (hτ : c.Centers P b hf τ)
    (hfreq : FrequencyBox a R β A F₀ H ω γ U c.short c.long)
    (hpred : Forecast.Model a R (μ/4) β E D₃ L₃ ξ₃ U c.short c.long ω γ K W M Q Φ Ψ v)
    (ht : v = Forecast.terminal c.before β Y.ε Y.z)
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
    (hB : ∀ t, (w t).B ≤ B₂)
    (hY : c.before.HistoryData X b hf F₁ G₁ q (itinerary P b) U e K W H d ξ ψ ν D γ Y)
    (hparam : Clock.forecast (c := c) β X₁ =
      c.spliceParam start₀ (c.before.parameters β Y.ε Y.z))
    (hdata : ∀ t, c.Measurements start₀ K₁ j a R (μ/4) μ U K f₀
      (runTrace c β ω γ (runs t)) prior₀) :
    ∃ t : (box₀).box, ∃ z : c.Shot a R β (μ/4) μ E δ T ω δ₁,
      z.z = t.val ∧ z.r = runs t ∧
      c.HistoryData X b hf F₁ G₁ q (itinerary P b) U e K W H d ξ ψ ν D γ z := by

  obtain ⟨hcap,heb⟩ := h.data.history_caps (c := c) (φ := φ) (Y := Y) hprimary hsecondary
    henergy hmom htag hc hfreq hpred ht hmodel hy w hB hY hdata
  rw [← hsecondary.active] at hfit
  exact h.history_shot (c := c) (Y := Y) (u := start₀) (φ := φ) hfit hroom hν hprofile htag hK hc hδ hd hτ
    hfreq hmodel hdrift hm hx hy w hw hθ hY hparam (hfreq.boxes (M+1) M).beta.le
    hmom hsecondary.gains hsecondary.scale (fun t => (hB t).trans hsecondary.freq)
    hdata hcap heb

end Extension

end Kirchhoff.Unified.Stage
