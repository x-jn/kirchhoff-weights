module

public import Unified.RetimingShot
public import Unified.InverseIdealClock

@[expose] public section

/-!
# Common centers and stopped companion arcs

A signed time changes only its proof of membership in the edge.
The ideal companion and its whole comparison window can be reused
without solving either initial value problem again.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade Cascade.Factors Cascade.MarkTemplates
open Damping.Waits (err)

variable {σ : Type} {p M : ℕ} [NeZero p] {c c' : Clock σ p M} (h : Retiming c c')
    {a R β H E r D S : ℝ} {ω δ W η : Label → ℝ} {U ε T τ d m : ℕ → ℝ}
    {z : c.Path} {e : Fin M} {i j : c.Time e}
    {x v Y V : Label → ℝ → ℝ}

include h

theorem inputAxis (e : Fin M) (i : c.Time e) :
    c'.inputAxis e (h.time e i) = c.inputAxis e i := by
  apply Subtype.ext
  change c'.omitted (c'.stamp e (h.time e i)) = c.omitted (c.stamp e i)
  rw [h.stamp, h.omitted (c.stamp_le e i)]

theorem activeChart (hz : c.Matches z) (e : Fin M) (i : c.Time e) :
    c'.activeChart (h.path z) e (h.time e i) = c.activeChart z e i := by
  unfold Clock.activeChart
  simp only [h.stamp, h.chart hz]

theorem posAt (hz : c.Matches z) (ε : ℕ → ℝ) {s : ℕ} (hs : s ≤ c.N) :
    c'.posAt β ε (h.path z) s = c.posAt β ε z s := by
  funext l t
  rw [Clock.posAt, Clock.posAt, h.state hz ε hs]

theorem velAt (hz : c.Matches z) (ε : ℕ → ℝ) {s : ℕ} (hs : s ≤ c.N) :
    c'.velAt β ε (h.path z) s = c.velAt β ε z s := by
  funext l t
  rw [Clock.velAt, Clock.velAt, h.state hz ε hs]

theorem stoppedInput (hz : c.Matches z)
    (hu : c.stoppedInput a R β H E r ω δ W η ε T τ d m z e i j x v Y V D S) :
    c'.stoppedInput a R β H E r ω δ W η ε T τ d m (h.path z) e
      (h.time e i) (h.time e j) x v Y V D S := by
  have hs := c.stamp_le e i
  simp only [Clock.stoppedInput, h.stamp, h.energyAt, h.unit a R hs, h.drag a R δ hs,
    h.inputAxis, h.activeChart hz, h.posAt hz ε hs, h.velAt hz ε hs]
  exact hu

theorem companion {η₀ : ℕ → Label → ℝ} (hz : c.Matches z)
    (hu : c.Companion a R β H E ω δ η₀ U ε T τ d m z e i j x v D) :
    c'.Companion a R β H E ω δ η₀ U ε T τ d m (h.path z) e
      (h.time e i) (h.time e j) x v D := by
  obtain ⟨hm,Y,V,S,hs,he,hi,hx⟩ := hu
  refine ⟨?_,Y,V,S,h.stoppedInput hz hs,?_,hi,hx⟩
  · rw [h.stamp, h.margin hz (c.stamp_le e i)]
    exact hm
  rw [h.stamp, h.energyAt]
  exact he

theorem companions {η₀ : ℕ → Label → ℝ} {y : Run} (hz : c.Matches z)
    (hu : ∀ e (i j : c.Time e), j.val = i.val + 1 →
      c.Companion a R β H E ω δ η₀ U ε T τ d m z e i j
        (y.x (c.stamp e i)) (y.v (c.stamp e i)) (y.D (c.stamp e i))) :
    ∀ e (i j : c'.Time e), j.val = i.val + 1 →
      c'.Companion a R β H E ω δ η₀ U ε T τ d m (h.path z) e i j
        (y.x (c'.stamp e i)) (y.v (c'.stamp e i)) (y.D (c'.stamp e i)) := by
  intro e i j hj
  obtain ⟨i,rfl⟩ := h.time_surjective e i
  obtain ⟨j,rfl⟩ := h.time_surjective e j
  rw [h.stamp]
  exact h.companion hz (hu e i j hj)

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming

namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade Cascade.Factors Cascade.MarkTemplates

variable {p M : ℕ} [NeZero p] {c c' : Clock Bool p M} (h : Retiming c c')
    {a f g β E : ℝ} {y₀ : Key → Pair} {T₀ : Key → ℝ}
    {P : CutAssembly.System a f g β E y₀ T₀} {b : Values p}
    {hf : ∀ r, (P r).b.frame = CutFrame.frame r} {τ : ℕ → ℝ}

include h

theorem centers (ht : c.Centers P b hf τ) : c'.Centers P b hf τ := by
  intro e i j hj
  obtain ⟨i,rfl⟩ := h.time_surjective e i
  obtain ⟨j,rfl⟩ := h.time_surjective e j
  have hk : c'.m.kind e = c.m.kind e := congrArg (fun L => L.kind e) h.m
  rw [h.stamp, h.time_val, hk]
  exact ht e i j hj

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
