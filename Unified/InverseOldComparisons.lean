module

public import Unified.InverseOldSteps
public import Unified.InverseOldMixed
public import Unified.InverseOldDistance

@[expose] public section

/-!
# The old-edge comparison over the entire extension box

The only historical inputs are the preceding shot, its event windows
and its energy range. There is no trial-dependent estimate assumed
on any active row.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Cascade.Directions (Pair)
open Weights.Inverse Damping.Arcs

variable {p M K : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a R α μ β E d₀ T₁ A J : ℝ} {ω δ : Label → ℝ}
    {U : ℕ → ℝ} {u : Forecast.Start}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair}

abbrev incumbentBox (c : Clock Bool p (M+1))
    (Y : c.before.Shot a R β α μ E d₀ T₁ ω δ)
    (u : Forecast.Start) (φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair)
    (A J : ℝ) (U : ℕ → ℝ) (K : ℕ) :=
  c.forecastBox u (fun l j => c.before.state β Y.ε Y.z j l) φ
    a R α μ A J E U K (c.before.cost a R δ Y.r)

variable {f g δ₀ D μ₀ H T d ν ρ C m l k ψ B₀ ε L : ℝ} {B : Fin 4 → Return}
    {y₀ : Key → MarkTemplates.Pair} {T₀ : Key → ℝ} {P : CutAssembly.System a f g β E y₀ T₀}
    {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {τ τ' : ℕ → ℝ} {Y : c.before.Shot a R β α μ E d₀ T₁ ω δ}
    {runs : (c.incumbentBox Y u φ A J U K).box → Run}

theorem Paired.old_comparisons
    (hp : c.Paired a R β H E ω δ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => ν) (fun t : (c.incumbentBox Y u φ A J U K).box => t.val) runs)
    (ha : 0 < a) (hc : CutAssembly.selectedFamily P B δ₀ D μ₀ b hf)
    (hδ : 0 < δ₀) (hd : d ≤ δ₀) (hsrc : Sources P b hf ρ) (hτ : c.Centers P b hf τ)
    (hu : Arc.Uniform β E H T m ν d l k C ψ)
    (hx : c.BoxInputs a R α β E m H T d ν l ψ ω δ (localFreq a f g b) U 1 τ
      (c.incumbentBox Y u φ A J U K) (fun e i => signedPath P b hf (c.m.kind e) i.val))
    (hψ : ψ ≤ ρ) (ho : Arc.Precision β E H T m ν C ψ ε)
    (hB : 0 ≤ B₀) (hb : Arc.moveCost H T m ν * (energyCap a A μ + 1) ≤ B₀)
    (hr : Ready a R α U c.short c.long K)
    (hm : Loss.Moments a R α L c.short) (hL : 1 ≤ L)
    (hε : Y.ε = 1) (hτ' : c.before.Centers P b hf τ')
    (hen : ∀ s < c.center M, |c.before.energyAt Y.z s - E| ≤ ψ)
    (hold : ∀ e (i j : c.before.Time e), j.val = i.val+1 →
      c.before.Companion a R β H E ω δ (localFreq a f g b) U 1
        (fun _ => T) τ' (fun _ => d) (fun _ => ν) Y.z e i j
        (Y.r.x (c.before.stamp e i)) (Y.r.v (c.before.stamp e i)) (Y.r.D (c.before.stamp e i)))
    (t : (c.incumbentBox Y u φ A J U K).box) :
    OldComparisons a f g b (signedCut P) (fun _ _ => (β,E))
      (c.incumbentBox Y u φ A J U K).Y₀ t.val.1
      (c.activeOut (runs t)) (c.trialScale a R α U K) α B₀ ε := by
  refine OldComparisons.of_outputs hB (fun e i => (hr.weight_pos ..).le) ?_
  intro e he i j hj
  have hs := (c.stamp_lt hj).trans_le (c.strict.monotone he)
  have ht : c.stamp e i = c.before.stamp ⟨e.val,he⟩ i := c.prefix_stamp ⟨e.val,he⟩ i
  have h₀ := hold ⟨e.val,he⟩ i j hj
  rw [← ht] at h₀
  have h₁ := old_energy_reading Y (t := t) hs
  have h₂ := Launched.old_distance Y (t := t) (hp.launch t) hs hr hm hL hε
    (c.owner_eq (c.stamp_mem e i).1 (c.stamp_lt hj))
  have h₃ := hp.previous_outputs (r := Y.r) ha hc hδ hd hsrc hτ hu hx hψ c.trial_anchored
    t ho hb Y.equations.agrees Y.small he hj (hen _ hs) (hτ.prior_eq hτ' he hj)
    (old_values (c := c) (e := e) Y u φ he i) h₀ (hr.weight_pos ..).le h₁ h₂
  dsimp only at h₃
  rw [← old_output (c := c) (e := e) Y u φ he hj] at h₃
  exact h₃

end Kirchhoff.Unified.Stage.Restore.Clock
