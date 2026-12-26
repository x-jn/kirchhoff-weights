module

public import Unified.ForecastPair
public import Unified.ForecastCompact

@[expose] public section

/-! # Marked model orbits on one return patch -/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade (Label)
open Cascade.MarkTemplates (Key Return)
open Weights.CutReference (MovingMarks)
open Weights.Coupled (markedPeriod)
open Damping.Arcs (ceiling)
open Filter Set

variable {β E J : ℝ} {B : Fin 4 → Return} {V : Set Key} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {k : Key} {S : Set Data}

def moving (m : MovingMarks β E B V y T) (k : Key) (n : ℕ)
    (h : Fin 2 → ℝ) (q : Parameter) : Orbit Label :=
  orbit n (q,h) (m.state k (q,h)) (m.period k (q,h))

theorem moving_period (m : MovingMarks β E B V y T) (k : Key) (n : ℕ)
    (h : Fin 2 → ℝ) (q : Parameter) :
    (moving m k n h q).period = markedPeriod m k (q,h) := rfl

theorem Patch.periodic (hp : Patch m k S) {p : Data} (hs : p ∈ S) :
    Modal.flow p.1.1 p.2 (m.state k p) (m.period k p) = m.state k p :=
  (hp.mark _ hs).periodic

theorem Patch.on_patch (hp : Patch m k S) :
    ∀ᶠ J : ℝ in atTop, ∀ n : ℕ, ∀ h : Fin 2 → ℝ, ∀ Q : Set Parameter,
      (∀ q ∈ Q, (q,h) ∈ S) → Marked (moving m k n h) Q n J J := by
  obtain ⟨H,h1,hH⟩ := ((eventually_ge_atTop (1:ℝ)).and hp.ranges).exists
  filter_upwards [hp.durations,hp.movement,eventually_ge_atTop (ceiling H)]
    with J ht hm hj n h Q hQ
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro q hq
    have hs := hQ q hq
    obtain ⟨hb,he,hf⟩ := hH (q,h) hs
    exact regular (hp.mark _ hs).section_mem h1 (hp.positive _ hs) hb he hf
      (hp.mark _ hs).positive (ht _ hs) hj n
  · intro q hq u hu
    have hs := hm (q,h) (hQ q hq) (u,h) (hQ u hu)
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm] at hs
    exact hs

theorem Patch.perturb (hp : Patch m k S) :
    ∀ᶠ J : ℝ in atTop, ∀ n : ℕ, ∀ q : Parameter, ∀ h h' : Fin 2 → ℝ,
      (q,h) ∈ S → (q,h') ∈ S →
        Weights.Old.Period.Close (moving m k n h q).period
          (moving m k n h' q).period (J * ‖h-h'‖) := by
  filter_upwards [hp.movement] with J hJ n q h h' hs hs'
  have ht := hJ (q,h) hs (q,h') hs'
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm] at ht
  exact ht

end Kirchhoff.Unified.Forecast.Native
