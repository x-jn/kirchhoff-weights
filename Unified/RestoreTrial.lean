module

public import Unified.RestoreLaunch
public import Unified.ForecastSigned

@[expose] public section

/-!
# Physical opening on the signed trial boxes

The model belongs to the half-radius parameter ball. The independent
choices of the trial and arc constants are linked only by LaunchScale.
There are no input transversality hypotheses on an individual trial.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Damping.Sparse (FrequencyBox)

variable {p M K W : ℕ} [NeZero p]
    {a f g β E δ D₀ μ H T d ξ η L₀ ψ F B₁ v : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ κ₀ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants}

variable {c : Clock Bool p (M+1)}
variable {X₁ : Parameters c.m (Forecast.State Label)} {Y : c.State}
    {Z : c.SideValues} {E₀ : Energy c.N}

local notation "box₁" => c.trial a R (μ/4) μ H₀ q.J E U K Y Z E₀
local notation "ref₁" => signedTable c.m b X hf

theorem TrialData.open_trial
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hr : Room X η L₀) (hb : ∀ j, Profile.factors b j ∈ closedBall (1 : Profile.Quad) η)
    (hg : ∀ k : EdgeTypes.K p Bool, Ideal.Bounds (base β E a f g b k) H ξ)
    (hw : Ideal.Aperture D₀ H T δ d v ξ)
    (hu : Arc.Uniform β E H T δ v d δ κ₀ B₀ ψ)
    (hfreq : FrequencyBox a R β A F H ω γ U c.short c.long)
    (hω : ∀ l, |ω l - R * Ω a f g b l| ≤ 1)
    (hscale : LaunchScale a R μ L ψ ν D H₀ q.J U c.short c.long)
    (hmodel : c.BoxModel a R (μ/4) β B₁ D U K box₁ X₁ ref₁ (closedBall (β,E) (ν/2))) :
    ∃ (τ : ℕ → ℝ) (runs : (box₁).box → Run), c.Centers P b hf τ ∧
      c.Paired a R β H E ω (dragOf β ω γ) (localFreq a f g b) U 1 (fun _ => T) τ
        (fun _ => d) (fun _ => v) (fun t : (box₁).box => t.val) runs ∧
      c.BoxInputs a R (μ/4) β E δ H T d v δ ψ ω (dragOf β ω γ) (localFreq a f g b)
        U 1 τ box₁ (fun e i => signedPath P b hf (c.m.kind e) i.val) ∧
      (∀ t : (box₁).box, ∀ s ≤ c.N, 0 < c.margin β t.val s) ∧
      (∀ j, (box₁).E₀ j + (box₁).energyRad j ≤ H) ∧
      ∀ t : (box₁).box, ∀ s ≤ c.N, δ^2/2 ≤ c.margin β t.val s := by
  have hs := h.scales.trial
  obtain ⟨hD,hJ,hH,hL,_⟩ := hs.const
  have hreg : Regular ref₁ I (μ/4) L (closedBall (β,E) (ν/2)) := by
    cases c with
    | mk tag S V' out =>
      change tag = _ at htag
      subst tag
      exact (h.half_reference hp hs.room.1.le M).1
  have hμ := hs.ready.alpha.trans hs.calm.1.gap
  have hcap := cap_nonneg hs.ready.apos hμ hH
  exact Clock.selected_open (c := c) (B := box₁) hs.ready.apos hc hg hw hfreq
    (fun n l _ => relative_error hs.ready.toSchedule hs.ready.one hω n l)
    hu.energy hu.radius hscale.opening hs.ready hJ hD hcap hL hmodel.start.anchored
    rfl rfl (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => rfl)
    hmodel.readings (hmodel.earlier.model hs.ready.toSchedule hD)
    hreg (mem_closedBall_self (div_nonneg hs.room.1.le (by norm_num))) hmodel.inside
    (fun e i => (mem_closedBall.mp (hmodel.inside e i)).trans hscale.gap)
    (signed_nominal hr hs.ready.apos hf hb c.m)

end Kirchhoff.Unified.Stage
