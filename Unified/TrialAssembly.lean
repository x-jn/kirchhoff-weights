module

public import Unified.TrialModel
public import Unified.BootstrapForecast
public import Unified.InverseExtension

@[expose] public section

/-! # Verification of the initial trial and its energy coordinate -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock
open Cascade Cascade.EdgeTypes Weights.Inverse Bootstrap
open Cascade.Directions (Pair)
open Cascade.UniformInverse (first last)
open Forecast (Parameter)
open Damping.Waits (incoming cutoff)
open Real

variable {σ : Type} {p M W : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {a R α μ L D A E B : ℝ} {V : ℕ → ℝ} {K : ℕ}
    (g : Forecast.Start) (X : Label → ℕ → Pair)
    (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)
    (oldQ : Parameters c.before.m Parameter)
    {q : Stage.Passive.Constants} {Q : Set Parameter}

theorem forecast_jump
    (h : c.follows X φ oldQ a R α D V)
    (hs : Bootstrap.Scale a R α μ L 1 D V c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hr : Regular (c.refValues φ) I α L Q)
    (hm : CommonMark (c.refValues φ) I μ L Q)
    (hq : ∀ e i, c.spliceParam g oldQ e i ∈ Q)
    (hchange : ∀ e : Fin (M+1), M = e.val+1 →
      dist (c.spliceParam g oldQ (Fin.last M) (first _ _))
        (c.spliceParam g oldQ e (last _ _)) ≤ allowance L 1 * delta α c.short K M) :
    JumpBound c.m (c.trialScale a R α V K)
      (modelJump c.m I (g.centerY c (c.prefixValues X) φ)) (D+1) :=
  (c.forecast_prefix g X φ oldQ h).forecast_jump hs.toSchedule hp hs.rate hs.gap.le
    hD hL hs.internal hr hm hq (c.prior_joined g X φ) hchange

/-- These are the input inequalities for the Brouwer argument. -/
structure Initial (a B : ℝ) (b : c.Box) : Prop where
  anchored : b.Anchored
  calendar : ItineraryWeight c.m b.w (exp b.α) (a * exp b.α)
  alpha : 0 ≤ b.α
  jump : JumpBound c.m b.w (modelJump c.m I b.Y₀) B
  passive : ∀ i u, ‖b.Z₀ i u‖ ≤ b.rad i u
  shift : ∀ i u, 0 ≤ b.step i u
  inner : ∀ i, ‖b.active i b.Y₀‖ ≤ b.rad i (b.bound i) ∧
    ‖b.active i b.Y₀ - b.Z₀ i (b.bound i)‖ ≤ b.step i (b.bound i)
  first : b.E₀ 0 = b.E
  energy : ∀ n, 0 ≤ b.energyRad n


theorem initial_forecast {q₀ : Parameter} {r v η F : ℝ}
    (h : c.follows X φ oldQ a R α D V)
    (hs : Bootstrap.Scale a R α μ L 1 D V c.short c.long)
    (u : Stage.Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (hPred : Forecast.Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ F r v η (Forecast.sizes α c.short))
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hA : 0 ≤ A) (hB : D+1 ≤ B)
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hr : Regular (c.refValues φ) I α L Q)
    (hm : CommonMark (c.refValues φ) I μ L Q)
    (he : ExternalSize (c.refValues φ) I α (q.E-1) Q)
    (hq : ∀ e i, c.spliceParam g oldQ e i ∈ Q)
    (hchange : ∀ e : Fin (M+1), M = e.val+1 →
      dist (c.spliceParam g oldQ (Fin.last M) (first _ _))
        (c.spliceParam g oldQ e (last _ _)) ≤ allowance L 1 * delta α c.short K M)
    (hx : ∀ i : c.Slot, ∀ j : i.Local c.N, i.index j < c.center M →
      ‖X (c.slotLabel i) (i.index j)‖ ≤ cutoff α c.short (c.slotLabel i).1)
    (E : ℝ) (loss : ℕ → ℝ) :
    c.Initial a B (c.forecastBox g X φ a R α μ A q.J E V K loss) := by
  let b := c.forecastBox g X φ a R α μ A q.J E V K loss
  have hw : ItineraryWeight c.m b.w (exp b.α) (a*exp b.α) :=
    c.trial_itinerary hs.toSchedule hs.rate
  have h0 : JumpBound c.m b.w (modelJump c.m I b.Y₀) (D+1) :=
    c.forecast_jump g X φ oldQ h hs hp hD hL hr hm hq hchange
  have hz : ∀ i : c.Slot, ∀ j : i.Local c.N, ‖g.centerZ c X i j‖ ≤
      cutoff α c.short (c.slotLabel i).1 :=
    fun i j => g.centerZ_size c X hPred hp u i j (hx i j)
  have hy := c.forecast_exterior g X φ oldQ h hs.toSchedule hD hs.size he hq
  refine ⟨c.trial_anchored,hw,hs.rate.le,
     SwitchBox.jump_increase (b := b) h0 hB hw,hz,
     c.trial_shift hs.toSchedule,?_,energyUpdate_zero ..,c.trial_energy hs.toSchedule hA u.positive⟩
  exact c.trial_anchor u.damping.toReady u.quarter hz (c.trial_cutoff u hp hS hy)
    (fun i hi => g.center_anchor_old c X _ φ i hi (c.prefix_anchor X i))

end Kirchhoff.Unified.Stage.Restore.Clock
