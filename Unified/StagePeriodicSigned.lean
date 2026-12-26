module

public import Unified.StagePeriodicFar
public import Unified.ForecastTimer
public import Unified.CutChart

@[expose] public section

/-!
# Signed chart and time window for every long return

The physical integer used for both estimates is recovered from the
same chronological step. In particular the comparison uses the high
coordinate sign belonging to that step, even on the right arm.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Factors Cascade.EdgeTypes Forecast.Native Damping.Arcs Finset Metric
open Cascade.MarkTemplates (Key Return)
open Weights.CutReference (MovingMarks Room Four)
open Loss (modelGap)

variable {p M K s : ℕ} [NeZero p]
    {a R f g β E ρ μ H T m ν w C A L ξ η δ : ℝ} {ω : Label → ℝ} {τ : ℕ → ℝ}
    {B : Fin 4 → Return} {V : Set Key} {y : Key → Pair} {T₀ : Key → ℝ}
    {u : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four u P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {γ : ℝ → ℝ} {v : Forecast.State Label} {U S₀ H₀ : ℕ → ℝ} {out : ℕ → ℕ}

local notation "c₀" => signedClock P p (M+1) S₀ H₀ out
local notation "A₀" => Forecast.Native.physical u a f g ω R
local notation "G" => Select.candidateStart a R β ω γ K M (A₀ M) (A₀ (M+1)) v

theorem signed_periodic
    (hr : Room X ρ C) (hp : Patches u a f g ρ) (hμ : μ ≤ ρ)
    (hF : 0 < f) (hfg : f < g)
    (hsmall : 1 / R ≤ ρ) (hb : ∀ j, Profile.factors b j ∈ closedBall (1 : Profile.Quad) ρ)
    (hw : ∀ i, |ω i - R * Ω a f g b i| ≤ 1)
    (hquad : Select.actualQuad a f g ω R M ∈ closedBall (1 : Profile.Quad) ρ)
    (hsign : ∀ j d, signs P j d 0 = 1)
    (hpar : ∀ j, ∀ q ∈ region a f g β E ρ j, 1 ≤ H*q.1.1 ∧ q.1.1 ≤ H ∧ q.1.2 ≤ H)
    (hvel : ∀ j, ∀ q ∈ region a f g β E ρ j, m ≤ (u.state (vertex a f g j) q).2 0)
    (hν : 3*ν ≤ L⁻¹*m)
    (hwidth : ceiling H * activeSpeed (ceiling H) T * w ≤ ν)
    (ht : TimerAt X ρ μ w δ η 1 R)
    (hη : η ≤ 1) (hξ : ξ ≤ δ) (hδ : δ ≤ ρ)
    (hτ : (c₀).Centers P b hf τ)
    (hs : s ∈ Ico ((c₀).center M) (c₀).N)
    (hgate : Gate T (τ s) w 1 ν)
    (hbox : Forecast.EdgeBox a R β A L H U S₀ H₀ ω γ M)
    (hq : (c₀).forecastParam G s ∈ closedBall (β,E) ξ)
    (hgap : modelGap μ ((c₀).center M + (c₀).out M) s < η) :
    Nonempty ((c₀).Periodic G (fun e => signedValue b X hf ((c₀).m.kind e)) a R μ H T m ν w C ω 1 τ ((c₀).center M + (c₀).out M) s) := by
  have hq₀ := (closedBall_subset_closedBall hξ) hq
  have hq' := (closedBall_subset_closedBall hδ) hq₀
  have hclock := hbox.schedule
  obtain ⟨hs₁,hs₂⟩ := mem_Ico.mp hs
  obtain ⟨e,i,j,hi,hj⟩ := (c₀).locate hs₂
  have he : e.val = M := by
    have ho := (c₀).owner_eq ((c₀).stamp_mem e i).1 ((c₀).stamp_lt hj)
    rw [hi] at ho
    exact ho.symm.trans ((c₀).owner_eq hs₁ hs₂)
  have hn : (c₀).mark s = M+(side i.val).toNat := by
    rw [← hi,mark_stamp,he]
  have htime := ht.mark hb hw hquad hτ e i he hi hs₂ hq₀ hgap
  rw [hn] at htime
  exact far_periodic hp hF hfg hquad hbox hsign hpar hvel hν hwidth hs hgate
    (hgap.trans_le hη) hq' hn htime
    (signed_chart hr hclock.growth.le hclock.rpos hsmall hf hb hw hμ hq' hn)

end Kirchhoff.Unified.Stage.Restore.Clock
