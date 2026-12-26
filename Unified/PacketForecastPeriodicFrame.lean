module

public import Unified.StagePeriodicFrame
public import Unified.PacketForecastPeriodic

@[expose] public section

/-!
# Reading the single-period theorem at an arbitrary packet node

The period theorem uses only two projections of its argument.
A frozen datum with zero charge realizes prescribed values of
these two projections without imposing a condition on the history.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Forecast.Native Damping.Arcs Loss
open Damping.Transfer.Modal (relative)
open Forecast (speed)

variable {σ : Type} {p M n s f : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → ℝ × ℝ}
    {a R μ H T m ν w P D : ℝ} {ω : Label → ℝ} {τ : ℕ → ℝ}
    {z : Pair} {q : Data} {B : MarkTemplates.Return} {ε : Fin 2 → ℝ}


private def frozen (q : Forecast.Parameter) (o : Forecast.Orbit Label) : Forecast.Start :=
  ⟨⟨q.1,∅,0,0⟩,fun _ => o,fun _ => o,⟨0,q.2⟩⟩

omit [NeZero p] in
private theorem frozen_param (c : Clock σ p (M+1)) (q : Forecast.Parameter)
    (o : Forecast.Orbit Label) (s : ℕ) : c.forecastParam (frozen q o) s = q := by
  let g := frozen q o
  have hv (n i : ℕ) : (Forecast.trajectory g.b g.P g.Q g.z n i).energy = q.2 := by
    induction i with
    | zero => rw [Forecast.trajectory_zero]; rfl
    | succ i ih =>
      rw [Forecast.trajectory_step]
      simp only [Forecast.step,ih,Forecast.charge,rate,Forecast.Scale.d]
      simp [g,frozen]
  change Forecast.view g.b (Forecast.trajectory g.b g.P g.Q g.z (c.out M) (s-c.center M)) = q
  simp only [Forecast.view,Forecast.parameter,hv]
  simp [g,frozen,Forecast.component,Forecast.values,potential]

omit [NeZero p] in
private theorem frozen_orbit (c : Clock σ p (M+1)) (q : Forecast.Parameter)
    (o : Forecast.Orbit Label) (s : ℕ) : c.forecastOrbit (frozen q o) s = o := by
  simp [forecastOrbit,Forecast.leg,Forecast.mark,frozen]

theorem Periodic.toPacket {g : Forecast.Start} {e : ℕ → ℝ}
    {q : Forecast.Parameter} {o : Forecast.Orbit Label}
    (b : c.Periodic g φ a R μ H T m ν w P ω e τ f s)
    (hq : c.forecastParam g s = q) (ho : c.forecastOrbit g s = o) :
    Nonempty (c.PacketPeriodic q o φ a R μ H T m ν w P ω e τ f s) := by
  subst q o
  exact ⟨⟨b.y,b.u,b.bound,b.level,b.position,b.speed,b.crossing,b.chart,b.coeff,b.velocity⟩⟩

theorem packet_periodic_of_mark
    (ha : 0 < a) (hn : n = M ∨ n = M+1)
    (hε : ∀ i, ε i ^ 2 = 1) (h₀ : ε 0 = 1)
    (hM : Weights.CutReference.MarkAt B q z D)
    (hr : q.2 = pairRates ω R a n)
    (hH : 1 ≤ H) (hT : 0 ≤ T) (hβ : 0 < q.1.1)
    (hb : q.1.1 ≤ H) (hk : 1 ≤ H * q.1.1) (he : q.1.2 ≤ H)
    (hf : ∀ i ∈ activeAt M, |relative a R (M/4) ω i| ≤ H)
    (hs : ∀ i ∈ activeAt M, relative a R (M/4) ω i ^ 2 ≤ H)
    (hl : c.omitted s = low n) (hl' : c.omitted (s+1) = low n)
    (hm : m ≤ z.2 0) (hν : 3*ν ≤ relative a R (M/4) ω (low n) * z.2 0)
    (hg : Gate T (τ s) w 1 ν) (ht : |D/speed a M n - τ s| < w)
    (hd : ceiling H * activeSpeed (ceiling H) T * w ≤ ν)
    (hx : ∀ e : Fin (M+1), ∀ i : c.Time e, e.val = M → c.stamp e i = s →
      ∀ k : c.Axis e, ‖φ e i.val q.1 k - initial n (Modal.reflectPairs ε z) (c.label e i k)‖ ≤
        P * (modelGap μ f s + (Damping.Waits.freq R a (M/4))⁻¹)) :
    Nonempty (c.PacketPeriodic q.1 ((orbit n q z D).readAt (speed a M n)) φ a R μ H T m ν w P ω (fun _ => 1) τ f s) := by
  let o := (orbit n q z D).readAt (speed a M n)
  have hq := frozen_param c q.1 o s
  have ho := frozen_orbit c q.1 o s
  obtain ⟨b⟩ := periodic_of_mark ha hn hε h₀ hM hq.symm hr ho hH hT hβ hb hk he hf hs
    hl hl' hm hν hg ht hd hx
  exact b.toPacket hq ho

end Kirchhoff.Unified.Stage.Restore.Clock
