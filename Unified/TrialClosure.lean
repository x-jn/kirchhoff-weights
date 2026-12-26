module

public import Unified.TrialTarget
public import Unified.TrialSystem
public import Unified.TrialRecover
public import Unified.RestoreGates
public import Damping.SparseShot

@[expose] public section

/-!
# The fixed point in a signed extension

All four components of the map are computed from a single stopped
trajectory. The target follows both scalar parameters. Continuity
only uses the reference on the parameter ball.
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
theorem TrialData.at_clock
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out) :
    Regular ref₀ I (μ/4) L (closedBall (β,E) ν) ∧
    ExternalSize ref₀ I μ L (closedBall (β,E) ν) ∧
    CommonMark ref₀ I μ L (closedBall (β,E) ν) ∧
    BandEstimate c.m I (EdgeTypes.derivatives P b hf)
      (periodTable β E a f g b y B false) (periodTable β E a f g b y B true)
      a (μ/4) κ C ∧
    Improves c a R (μ/4) β E f g A T B₀ κ (coarse a μ H₀ D q.J L) D b (signedCut P)
      (periodTable β E a f g b y B false) (periodTable β E a f g b y B true) U ref₀ := by
  cases c with
  | mk tag S V u =>
    change tag = _ at htag
    subst tag
    exact h.stages u hp M

theorem TrialData.fixed_point
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (hb : TrialBudget a μ L ρ₁ C D H₀ Λ H₂ B₁ q.J ν) (hC : 0 < C)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (hK : 2 ≤ K)
    (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ b hf)
    (hfreq : FrequencyBox a R β A F₀ H ω γ U c.short c.long)
    (hmodel : c.BoxModel a R (μ/4) β B₁ D U K box₀ X₁ ref₀ (closedBall (β,E) (ν/2)))
    (hd : EdgeDrift (Clock.forecast (c := c) β X₁)
      (pureWeight c.m a R U c.short c.long c.out) Λ)
    (hm : ∀ t : (box₀).box, ∀ s ≤ c.N, 0 ≤ c.margin β t.val s)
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
    ∃ t : (box₀).box, c.FixedAt a R β ω δ₁ e K F₁ G₁ box₀ runs map₀ t ∧
      BandsClose c.m F₁ G₁ (c.bandsAt a R β ω δ₁ e K (runs t)) κ ∧
      FixedEnds c.m I (c.bandsAt a R β ω δ₁ e K (runs t)) := by
  have h0 := hmodel.start
  obtain ⟨t₀,ht₀⟩ := h0.nonempty hC hb.one hb.nonneg hb.equality
  have hp₀ := (w ⟨t₀,ht₀⟩).prepared
  have hbands : ∀ t, PreparedBands (itinerary P b) c.short c.long e K (M+1)
      (c.reduced a R β ω δ₁ (runs t)) q.B q.c θ μ := by
    intro t
    exact (hw t) ▸ (w t).bands
  obtain ⟨hp',hf'⟩ := c.selected_periods htag hc
  obtain ⟨hr,he,_,hi,_⟩ := h.at_clock htag hp
  have hx : Continuous (map₀) := by
    apply Clock.continuous_target (b := box₀) c β 1 hr h.scales.trial.const.2.2.2.1
    intro t
    exact (h.scales.trial.all (t := t) hp hmodel.readings hmodel.earlier hmodel.inside hd
      hr he (fun _ _ => abs_one) (hm t)).1
  exact h0.solve hy.toPassage (hy.windows hfreq) hi hc.profiles.hyper_left
    hc.profiles.hyper_right hb.one hb.nonneg hC hb.equality
    (threshold_pos hb.one hb.positive).le le_rfl hp₀ hK hθ.1 hθ.2 hbands hp' hf'
    hx hend hshot hcap heb

end Kirchhoff.Unified.Stage
