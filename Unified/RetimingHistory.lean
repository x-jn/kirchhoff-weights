module

public import Unified.RetimingHistoryBuild
public import Unified.RetimingHistoryTransport
public import Unified.RetimingHistoryPrior

@[expose] public section

/-!
# The reusable signed history

At a recovered fixed point all its inductive bounds come from the
same trial.  The energy estimate is read off the input box, whereas
the half-radius parameter estimate uses the recovered equations.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.HistoryData

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Cascade.Trial.Active (Periods)
open Weights.CutReference Weights.Inverse Metric
open Damping.Sparse (runTrace)

variable {p M K W : ℕ} [NeZero p]
    {a f g β E R α μ l T : ℝ} {ω : Label → ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y₀ : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y₀ T₀} {P : CutAssembly.System a f g β E y₀ T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {F G : Periods (S (p := p) (σ := Bool))} {q : Passive.Constants}
    {route : HalfStay.Route} {U τ : ℕ → ℝ} {e : ℕ → ℕ}
    {H d m ψ ν D κ : ℝ} {γ : ℝ → ℝ}

variable {c : Clock Bool p (M+1)} {box : c.Box} {runs : box.box → Run}
    {A C L Λ κₜ H₀ B₀ F₀ b₀ : ℝ} {Y₀ : c.State}

local notation "δ₁" => dragOf β ω γ

/-- The last four recovered fields are exactly the data returned by
`TrialData.recover`. The existing prepared trial supplies the bound
on the extra counts. -/
theorem of_recovered
    (hd : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (ho : c.out = Weights.Phase.outgoing c.short c.long e)
    (hfreq : Damping.Sparse.FrequencyBox a R β A F₀ H ω γ U c.short c.long)
    (hτ : c.Centers P b hf τ)
    (hx : c.BoxInputs a R (μ/4) β E b₀ H T d m l ψ ω δ₁ (localFreq a f g b) U 1 τ box Y₀)
    (hp : c.Paired a R β H E ω δ₁ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => m) (fun t : box.box => t.val) runs)
    (t : box.box)
    (u : Passive.PreparedTrial q a R (μ/4) μ U c.short c.long e K W (M+1)
      (runTrace c β ω γ (runs t)) (c.reduced a R β ω δ₁ (runs t)) route)
    (y : c.Shot a R β (μ/4) μ E l T ω δ₁)
    (hz : y.z = t.val) (hr : y.r = runs t) (hε : y.ε = 1)
    (ha : c.Accurate a R (μ/4) β μ E l T D κ U e K F G (signedTable c.m b X hf) y) :
    c.HistoryData X b hf F G q route U e K W H d m ψ ν D γ y := by
  have hallowed : Allowed c.short c.long W c.out := by
    rw [ho]
    exact Weights.Phase.common_allowed _ _ u.extra
  exact of_paired y t ho hτ hp hz hr hε (fun s _ => hx.trial_energy t s)
    (hd.prior_parameters y hfreq hallowed) ha u


/-- Package the existential conclusion of the signed decision theorem.
The selected trial point remains available for estimates comparing this
solution to the proposed transfer on the new edge. -/
theorem of_decision
    (hd : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (he : Weights.Phase.outgoing c.short c.long e = c.out)
    (hfreq : Damping.Sparse.FrequencyBox a R β A F₀ H ω γ U c.short c.long)
    (hτ : c.Centers P b hf τ)
    (hx : c.BoxInputs a R (μ/4) β E b₀ H T d m l ψ ω δ₁ (localFreq a f g b) U 1 τ box Y₀)
    (hp : c.Paired a R β H E ω δ₁ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => m) (fun t : box.box => t.val) runs)
    (w : ∀ t, Passive.PreparedTrial q a R (μ/4) μ U c.short c.long e K W (M+1)
      (runTrace c β ω γ (runs t)) (c.reduced a R β ω δ₁ (runs t)) route)
    (hs : ∃ t : box.box, ∃ y : c.Shot a R β (μ/4) μ E l T ω δ₁,
      y.z = t.val ∧ y.r = runs t ∧ y.ε = 1 ∧
        c.Accurate a R (μ/4) β μ E l T D κ U e K F G (signedTable c.m b X hf) y) :
    ∃ t : box.box, ∃ y : c.Shot a R β (μ/4) μ E l T ω δ₁,
      y.z = t.val ∧ y.r = runs t ∧ c.HistoryData X b hf F G q route U e K W H d m ψ ν D γ y := by
  obtain ⟨t,y,hz,hr,hε,ha⟩ := hs
  exact ⟨t,y,hz,hr,of_recovered hd he.symm hfreq hτ hx hp t (w t) y hz hr hε ha⟩

end Kirchhoff.Unified.Stage.Restore.Clock.HistoryData
