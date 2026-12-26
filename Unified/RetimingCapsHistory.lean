module

public import Unified.RetimingCapsActive
public import Unified.RetimingCapsEnergy
public import Unified.RetimingCapsPrefix
public import Unified.RetimingCapsSolved
public import Unified.InverseOldComparisons
public import Unified.StageChoice
public import Unified.StageMeasuredCaps
public import Unified.ForecastAllowance
public import Unified.RestoreHistory

@[expose] public section

/-!
# Passive caps and energy bounds after a preceding shot
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Damping.Sparse (FrequencyBox runTrace)
open Weights.Coupled (itinerary)

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ₀ D₀ μ H T d ξ m l ψ F₀ B₁ : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U τ : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {e : ℕ → ℕ}
    {X₁ : Parameters c.m (Forecast.State Label)}
    {j : Loss.Input} {K₁ : Loss.Compact} {f₀ : ℕ}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair}

local notation "ref₀" => signedTable c.m b X hf
local notation "F₁" => periodTable β E a f g b y B false
local notation "G₁" => periodTable β E a f g b y B true
local notation "δ₁" => dragOf β ω γ

variable {D₂ P₂ η C₂ J B₂ G₂ c₂ A₂ Z₂ D₃ L₃ ξ₃ : ℝ} {Q : Set Forecast.Parameter}
    {Φ Ψ : Forecast.Parameter → Forecast.Orbit Label} {v : Forecast.State Label}
    {Y : c.before.Shot a R β (μ/4) μ E l T ω (dragOf β ω γ)}

local notation "start₀" => Select.candidateStart a R β ω γ K M Φ Ψ v
local notation "box₀" => c.incumbentBox Y start₀ φ K₁.leading q.J U K
local notation "map₀" => fun t : (box₀).box => target c β 1 t.val ref₀
local notation "prior₀" => runTrace c.before β ω γ Y.r

set_option maxHeartbeats 700000 in
theorem TrialData.history_caps
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ K₁.leading B₀ κ q K W U c.short c.long)
    (hprimary : Loss.Primary K₁ a H T m ξ D₂ P₂ η C₂)
    (hsecondary : Loss.Secondary K₁ j q a H T m ξ P₂ C₂ μ J L B₂ G₂ c₂ A₂ Z₂ K)
    (hready : EnergyReady a R (μ/4) U c.short c.long K W (K₁.secondary j a μ) K₁.recent)
    (hmom : Loss.Moments a R (μ/4) j.L c.short)
    (htag : c.tag = tags (signs P))
    (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ b hf)
    (hfreq : FrequencyBox a R β A F₀ H ω γ U c.short c.long)
    (hpred : Forecast.Model a R (μ/4) β E D₃ L₃ ξ₃ U c.short c.long ω γ K W M Q Φ Ψ v)
    (ht : v = Forecast.terminal c.before β Y.ε Y.z)
    (hmodel : c.BoxModel a R (μ/4) β B₁ D U K box₀ X₁ ref₀ (closedBall (β,E) (ν/2)))
    {runs : (box₀).box → Run}
    (hy : c.Paired a R β H E ω δ₁ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => ξ) (fun t : (box₀).box => t.val) runs)
    (w : ∀ t, Passive.PreparedTrial q a R (μ/4) μ U c.short c.long e K W (M+1)
      (runTrace c β ω γ (runs t)) (c.reduced a R β ω δ₁ (runs t)) (itinerary P b))
    (hB : ∀ t, (w t).B ≤ B₂)
    (hY : c.before.HistoryData X b hf F₁ G₁ q (itinerary P b) U e K W H d ξ ψ ν D γ Y)
    (hdata : ∀ t, c.Measurements start₀ K₁ j a R (μ/4) μ U K f₀
      (runTrace c β ω γ (runs t)) prior₀) :
    (box₀).Caps F₁ G₁ (fun t => c.bandsAt a R β ω δ₁ e K (runs t)) map₀
      (fun t => c.transfer a R β ω δ₁ (runs t)) (fun t => c.exponentAt a R δ₁ (runs t)) ∧
    (∀ t, (box₀).EnergyBounds (energyUpdate (box₀).E (c.cost a R δ₁ (runs t)) c.N)) := by
  have hp : Allowed c.short c.long W c.out := hY.allowed
  have ha := h.active_size (c := c) htag hp hsecondary.endpoint hmodel
  have hμ := h.scales.uniform.positive
  refine ⟨?_, hy.measured_energy_bounds (c := c) (g := start₀) (φ := φ)
    (X := fun i s => c.before.state β Y.ε Y.z s i) (old := c.before.cost a R δ₁ Y.r)
    (G := prior₀) (κ := K₁) (j := j) (f := f₀) (J := q.J)
    hready hmom hp hfreq hprimary.growth hμ w
    (c.previous_charge Y.r) hdata⟩
  obtain ⟨t₀⟩ := hY.prepared
  have hx (i : Label) (_hi : i ∈ (start₀).b.old) :
      c.before.state β Y.ε Y.z (c.center M) i = (start₀).t.z i := by
    rw [ht]
    rfl
  have hn : 0 ≤ 2 * Passive.price K₁.U K₁.T := by
    have hu := K₁.hU
    have hv := K₁.hT
    unfold Passive.price
    positivity
  refine c.measured_caps start₀ (fun i s => c.before.state β Y.ε Y.z s i) φ
    (P := F₁) (Q := G₁) (E := E) (old := c.before.cost a R δ₁ Y.r)
    (Y := map₀) (B := fun t => c.bandsAt a R β ω δ₁ e K (runs t))
    (F := fun t => runTrace c β ω γ (runs t))
    (A := fun t => c.reduced a R β ω δ₁ (runs t))
    (G := prior₀) (U := c.before.reduced a R β ω δ₁ Y.r) (κ := K₁) (l := j) (f := f₀)
    hp h.scales.uniform (fun _ => t₀) hY.clock hmom hsecondary.gains hpred.candidate.1
    rfl hx hsecondary.reference h.scales.short ha (Clock.prior_slot_size (c := c) Y)
    hc.profiles.hyper_left hc.profiles.hyper_right w ?_ ?_
    hsecondary.constant hsecondary.weight (fun _ => (hfreq.boxes (M+1) M).beta.le)
    (fun t => (hB t).trans hsecondary.freq)
    (fun t => (mul_le_mul_of_nonneg_left (hB t) hn).trans hsecondary.price) hdata
  · exact fun t i => Clock.signed_readings (c := c) hc htag (runs t) i
  · exact fun t => Clock.prior_slot_solved (c := c) Y hY.clock hY.lines (runs t)

end Kirchhoff.Unified.Stage
