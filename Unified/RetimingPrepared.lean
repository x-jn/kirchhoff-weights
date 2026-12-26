module

public import Unified.RetimingBands
public import Unified.RetimingPhase
public import Unified.RetimingTrial
public import Unified.StageBands

@[expose] public section

/-!
# Preparing the same physical trace for different future counts

A replacement active table may differ only beyond the old run.  All
constants and the guide of the original certificate are reused.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade Cascade.Directions
open Weights.Phase
open Damping.Transfer.Modal (Trace)

variable {M K W : ℕ} {q : Passive.Constants} {a R α μ : ℝ} {V S H : ℕ → ℝ}
    {e e' : ℕ → ℕ} {F : Trace Label} {U : Label → ℕ → Op} {z : HalfStay.Route}

abbrev phaseClock (M : ℕ) (S H : ℕ → ℝ) (e : ℕ → ℕ) : Clock Unit 1 M :=
  ⟨fun _ => (), S, H, Weights.Phase.outgoing S H e⟩

def preparedTrial_active (he : ∀ j < M, e j = e' j) (hextra : ∀ j, e' j ≤ W)
    (u : Passive.PreparedTrial q a R α μ V S H e K W M F U z)
    (A : ℕ → Finset Label) (ha : ∀ s < middle S H e M, A s = F.active s) :
    Passive.PreparedTrial q a R α μ V S H e' K W M (activate F A) U z := by
  have hc : Retiming (phaseClock M S H e) (phaseClock M S H e') :=
    of_outgoing rfl rfl rfl rfl rfl he
  exact {
    Q := u.Q
    X := u.X
    P := u.P
    b := u.b
    L := u.L
    C := u.C
    T := u.T
    m := u.m
    J := u.J
    M := u.M
    ε := u.ε
    κ := u.κ
    B := u.B
    Y := u.Y
    r := u.r
    θ := u.θ
    c := u.c
    t := u.t
    uniform := u.uniform
    extra := hextra
    trial := hc.trial ha u.trial
    constants := u.constants
    budget := u.budget
    width := u.width
    bounds := u.bounds
    reduced := fun i hi => (u.reduced i hi).trans (hc.plane F A a R (F.frequency i)).symm
    bands := preparedBands he (le_trans (by decide : 1 ≤ 2) u.width.large) u.bands
    prepared := u.prepared
    rate := u.rate
    decay := u.decay
    growth := u.growth
    nonneg := u.nonneg
    ratio := u.ratio
    covers := hc.covers ha u.covers
    regular := u.regular
    large := u.large
    duration := u.duration }

def preparedTrial (he : ∀ j < M, e j = e' j) (hextra : ∀ j, e' j ≤ W)
    (u : Passive.PreparedTrial q a R α μ V S H e K W M F U z) :
    Passive.PreparedTrial q a R α μ V S H e' K W M F U z :=
  preparedTrial_active he hextra u F.active (fun _ _ => rfl)

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
