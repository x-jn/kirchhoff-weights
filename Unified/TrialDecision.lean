module

public import Unified.TrialClosure
public import Unified.BootstrapRecover

@[expose] public section

/-!
# Recovery of the physical shot with the same duration and sign data

After taking a fixed point we retain its exact relation to the
trial box and the run. This is needed to transmit gate information
and preparation to the following stage.
-/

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
    {X₁ : Parameters c.m (Forecast.State Label)} {Y : c.State}
    {Z : c.SideValues} {E₀ : Energy c.N}

local notation "box₀" => c.trial a R (μ/4) μ H₀ q.J E U K Y Z E₀
local notation "ref₀" => signedTable c.m b X hf
local notation "F₁" => periodTable β E a f g b y B false
local notation "G₁" => periodTable β E a f g b y B true
local notation "δ₁" => dragOf β ω γ

local notation "map₀" => fun t : (box₀).box => target c β 1 t.val ref₀

theorem TrialData.shot
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (hb : TrialBudget a μ L ρ₁ C D H₀ Λ H₂ B₁ q.J ν) (hC : 0 < C)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (he : Weights.Phase.outgoing c.short c.long e = c.out)
    (hK : 2 ≤ K)
    (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ b hf)
    (hδ : 0 < δ₀) (hd : d ≤ δ₀) (hsrc : Clock.Sources P b hf ρ) (hτ : c.Centers P b hf τ)
    (hu : Arc.Uniform β E H T m ξ d l K₀ B₀ ψ)
    (hψ : (β+3)*ψ ≤ ρ) (hfreq : FrequencyBox a R β A F₀ H ω γ U c.short c.long)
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
    (hend : ∀ t : (box₀).box, EndComparisons c.m I F₁ G₁ (box₀).α (box₀).w
      (c.bandsAt a R β ω δ₁ e K (runs t)) Y (target c β 1 t.val ref₀) (budget H₂ B₁))
    (hshot : ∀ t : (box₀).box, Shots c.m I (EdgeTypes.derivatives P b hf) (box₀).α (box₀).w
      Y t.val.1 (c.activeOut (runs t)) H₂ B₁ (threshold H₂ q.J))
    (hcap : (box₀).Caps F₁ G₁ (fun t => c.bandsAt a R β ω δ₁ e K (runs t)) map₀
      (fun t => c.transfer a R β ω δ₁ (runs t)) (fun t => c.exponentAt a R δ₁ (runs t)))
    (heb : ∀ t, (box₀).EnergyBounds (energyUpdate (box₀).E (c.cost a R δ₁ (runs t)) c.N)) :
    ∃ t : (box₀).box, ∃ z : c.Shot a R β (μ/4) μ E l T ω δ₁,
      z.z = t.val ∧ z.r = runs t ∧ z.ε = 1 ∧
      c.Accurate a R (μ/4) β μ E l T D κ U e K F₁ G₁ ref₀ z := by
  obtain ⟨t,hsol,hclose,hfix⟩ := h.fixed_point hb hC htag hp hK hc hfreq hmodel
    hdrift hm hy w hw hθ hend hshot hcap heb
  have ht : (w t).t ∈ Set.Icc (0:ℝ) κ := (hw t).symm ▸ hθ
  have htrack := (Damping.Sparse.readings_of_selection hc htag (w t) he ht.1 ht.2).1
  refine ⟨t,h.recover htag hp hK (w t).rate hc hδ hd hsrc hτ hu hψ hfreq
    (hmodel.widen hb.inside.le) hx hy hsol hclose hfix ?_ htrack⟩
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

end Kirchhoff.Unified.Stage
