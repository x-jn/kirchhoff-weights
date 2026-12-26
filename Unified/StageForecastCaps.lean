module

public import Unified.StageEquations

@[expose] public section

/-!
# Passive update of the signed forecast box

Every trial path has its own trace. The matrix window at a switch
is read from that trace, with the same direction used for both the
model and the trial. The old prefix has one fixed prepared trace.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Cascade.EdgeTypes
open Cascade.Trial.Active (Periods)
open Damping.Waits Finset
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K W f : ℕ} [NeZero p] (c : Clock σ p (M+1))
    (g : Forecast.Start) (X : Label → ℕ → Pair)
    (φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair)
    {a R α μ D E A₀ r v η J L G₀ : ℝ} {V : ℕ → ℝ}
    {q : Passive.Constants} {e : ℕ → ℕ} {q₀ : Forecast.Parameter}
    {G : Trace Label} {U : Label → ℕ → Op} {z : HalfStay.Route}
    {P Q : Periods (S (p := p) (σ := σ))} {old : ℕ → ℝ}

theorem forecast_caps
    (u : Passive.PreparedTrial q a R α μ V c.short c.long e K W M G U z)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (hm : Loss.Moments a R α L c.short) (hg : Passive.Gains a L q.F q.C J G₀ K)
    (hp : Forecast.Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D r v η (Forecast.sizes α c.short))
    (hI : g.b.old = Forecast.oldLabels K M)
    (hX : ∀ i ∈ g.b.old, X i (c.center M) = g.t.z i)
    (hP : 1 ≤ q.P) (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hy : ∀ b : c.Slot, ‖b.active (g.centerY c (c.prefixValues X) φ)‖ ≤ q.E*b.factor α)
    (hz : ∀ b : c.Slot, ∀ j : b.Local c.N, b.index j < c.center M →
      ‖X (c.slotLabel b) (b.index j)‖ ≤ cutoff α c.short (c.slotLabel b).1)
    (hl : ∀ k j, MarkedFrames.Block (P k j)) (hr : ∀ k j, MarkedFrames.Block (Q k j))
    {F : (c.forecastBox g X φ a R α μ A₀ q.J E V K old).box → Trace Label}
    {A : (c.forecastBox g X φ a R α μ A₀ q.J E V K old).box → Label → ℕ → Op}
    {B : (c.forecastBox g X φ a R α μ A₀ q.J E V K old).box → Weights.Inverse.Bands c.m S}
    {Y : (c.forecastBox g X φ a R α μ A₀ q.J E V K old).box → c.State}
    (ht : ∀ t, Passive.PreparedTrial q a R α μ V c.short c.long e K W (M+1) (F t) (A t) z)
    (hb : ∀ t (b : c.Slot), c.Reading e K (A t) z b (b.product (B t)) (b.vector P Q))
    (hs : ∀ t (b : c.Slot), (c.slotLabel b).1+K+3 ≤ M/4 →
      c.Solved X a R e K (F t) G U b (b.vector P Q))
    (ha : ∀ t (b : c.Slot), (c.slotLabel b).1+K+3 ≤ M/4 →
      c.OldArcs a R α L J G₀ V K (F t) G (A t) U b)
    (hd : ∀ t (b : c.Slot), b.future = true → (c.slotLabel b).1+K+3 ≤ M/4 →
      ∀ j ∈ Ico (c.center M) c.N, ‖Passive.physical (A t (c.slotLabel b))
        (c.slotExponent a R (F t) b) j -
        Forecast.onEdgeMap g.b g.P g.Q g.z (c.out M) (c.slotLabel b) (c.center M) j‖ ≤
        q.L * Damping.Waits.freq R a (c.slotLabel b).1 * err V R a (M/4) *
          envelope q.envelopeA q.envelopeB μ f (c.trialWeight a R α V K) j) :
    SwitchBox.Caps (c.forecastBox g X φ a R α μ A₀ q.J E V K old) P Q B Y
      (fun t b => A t (c.slotLabel b)) (fun t b => c.slotExponent a R (F t) b) := by
  have hw : Allowed c.short c.long W c.out := by
    rw [he]
    exact Weights.Phase.common_allowed _ _ u.extra
  refine c.passive_caps (c.forecastBox g X φ a R α μ A₀ q.J E V K old)
    u.uniform hS rfl rfl rfl hy ?_ (fun _ _ => rfl) (fun _ _ => rfl) hl hr ?_
  · exact fun b j => g.centerZ_size c X hp hw u.uniform b j (hz b j)
  intro t b
  refine c.prepares_of_trial (ht t) he b (hb t b)
    (c.compared_of_old u he hm hg b (hb t b) ?_ (ha t b) ?_)
  · exact fun ho => c.old_equations g X φ hI hX b ho (hs t b ho)
  · exact fun hf ho => c.model_new g X hp hw hP hI b hf ho (hd t b hf ho)

end Kirchhoff.Unified.Stage.Restore.Clock
