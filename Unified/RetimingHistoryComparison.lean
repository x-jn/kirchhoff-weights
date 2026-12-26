module

public import Unified.RetimingHistory
public import Unified.InverseOldComparisons

@[expose] public section

/-!
# Applying the comparison estimate to a retained history
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.HistoryData

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Cascade.Trial.Active (Periods)
open Weights.CutReference Weights.Inverse Metric
open Damping.Arcs

variable {p M K W : ℕ} [NeZero p]
    {a f g β E R α μ l T : ℝ} {ω : Label → ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y₀ : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y₀ T₀} {P : CutAssembly.System a f g β E y₀ T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {F G : Periods (S (p := p) (σ := Bool))} {q : Passive.Constants}
    {route : HalfStay.Route} {U τ : ℕ → ℝ} {e : ℕ → ℕ}
    {H d m ψ ν D κ : ℝ} {γ : ℝ → ℝ}

variable {c : Clock Bool p (M+1)} {A J δ₀ D₀ μ₀ ρ C b₀ k B₀ ε L : ℝ}
    {u : Forecast.Start}
    {φ : ∀ j : Fin (M+1), ℤ → Forecast.Parameter → c.Axis j → Directions.Pair}
    {Y : c.before.Shot a R β α μ E l T ω (dragOf β ω γ)}
    {runs : (c.incumbentBox Y u φ A J U K).box → Run}

local notation "δ₁" => dragOf β ω γ
local notation "box₀" => c.incumbentBox Y u φ A J U K

theorem old_comparisons
    (h : c.before.HistoryData X b hf F G q route U e K W H d m ψ ν D γ Y)
    (hp : c.Paired a R β H E ω δ₁ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => m) (fun t : (box₀).box => t.val) runs)
    (ha : 0 < a) (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ₀ b hf)
    (hδ : 0 < δ₀) (hd : d ≤ δ₀) (hsrc : Sources P b hf ρ) (hτ : c.Centers P b hf τ)
    (hu : Arc.Uniform β E H T b₀ m d l k C ψ)
    (hx : c.BoxInputs a R α β E b₀ H T d m l ψ ω δ₁ (localFreq a f g b) U 1 τ
      box₀ (fun j i => signedPath P b hf (c.m.kind j) i.val))
    (hψ : ψ ≤ ρ) (ho : Arc.Precision β E H T b₀ m C ψ ε)
    (hB : 0 ≤ B₀) (hb : Arc.moveCost H T b₀ m * (energyCap a A μ + 1) ≤ B₀)
    (hr : Ready a R α U c.short c.long K)
    (hm : Loss.Moments a R α L c.short) (hL : 1 ≤ L)
    (t : (box₀).box) :
    OldComparisons a f g b (signedCut P) (fun _ _ => (β,E))
      (box₀).Y₀ t.val.1 (c.activeOut (runs t)) (c.trialScale a R α U K) α B₀ ε := by
  obtain ⟨τ',ht,hold⟩ := h.stops
  exact hp.old_comparisons ha hc hδ hd hsrc hτ hu hx hψ ho hB hb hr hm hL
    h.sign ht (fun s _ => h.energy_all s) hold t

end Kirchhoff.Unified.Stage.Restore.Clock.HistoryData
