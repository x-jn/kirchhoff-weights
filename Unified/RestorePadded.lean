module

public import Unified.RestoreOld
public import Unified.TrialPhysical

@[expose] public section

/-!
# Padded old shots on the new physical support

The actual old trajectory is reused. Rewriting the absolute source
time identifies both input axes, both frequency scales and the center
of the event window. Unused labels have identically zero trajectories.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Arcs
open Cascade.Directions (Pair)
open Damping.Waits (err)

variable {σ : Type} {p M : ℕ} [NeZero p]
    {c : Clock σ p (M+1)} {a R α β E b C T u m d ψ : ℝ} {ω δ : Label → ℝ}
    {η : ℕ → Label → ℝ} {U ε τ τ' : ℕ → ℝ}
    {B : c.Box} {Y₀ : c.State} {z : c.before.Path}
    {e : Fin (M+1)} {i j : c.Time e} {x₀ q : c.Axis e → Pair}
    {x v f g : Label → ℝ → ℝ} {D : ℝ}

abbrev OldStop (c : Clock σ p (M+1))
    (a R β E C T u m : ℝ) (ω δ : Label → ℝ)
    (η : ℕ → Label → ℝ) (U ε τ : ℕ → ℝ) (z : c.before.Path)
    (e : Fin (M+1)) (i j : c.Time e) (q : c.Axis e → Pair)
    (x v y w : Label → ℝ → ℝ) (D S : ℝ) :=
  let s := c.stamp e i
  StoppedAt (passive (M+1) e.val) (activeAt e.val) β C T (err U R a (e.val/4))
    E (c.before.energyAt z s) (ε s) (τ s) u (ε (s+1)) m
    (arcWeight a R e.val) (fun l => ω l / c.unit a R s) (c.drag a R δ s) (η e.val)
    (c.before.posAt β ε z s) (c.before.velAt β ε z s) x v y w
    (c.inputAxis e i) (c.inputAxis e j) (ActiveSlots.pad (c.retainActive e i) q) D S

theorem prefix_axis (c : Clock σ p (M+1)) {e : Fin (M+1)}
    (he : e.val < M) (i : c.Time e) :
    c.before.inputAxis ⟨e.val,he⟩ i = c.inputAxis e i := by
  apply Subtype.ext
  exact congrArg c.omitted (c.prefix_stamp ⟨e.val,he⟩ i).symm


theorem Companion.pad_old
    (he : e.val < M)
    (h : c.before.Companion a R β C E ω δ η U ε (fun _ => T) τ' (fun _ => u) (fun _ => m)
      z ⟨e.val,he⟩ i j x v D)
    (hz : c.before.Matches z) (ht : τ' (c.stamp e i) = τ (c.stamp e i))
    (hp : c.OldInput c.before a R β E b C T u m d ψ ω δ η U ε τ z e i j x₀ q f g)
    (hq : z.1 ⟨e.val,he⟩ i = q) :
    ∃ y w S, c.OldStop a R β E C T u m ω δ η U ε τ z e i j q x v y w D S := by
  obtain ⟨_,y,w,S,hstop,_,_,hoff⟩ := h
  have hstamp : c.stamp e i = c.before.stamp ⟨e.val,he⟩ i := c.prefix_stamp ⟨e.val,he⟩ i
  have hpad := pad_initial (c' := c.before) β ε z ⟨e.val,he⟩ i
  have hvs : Pad (passive M e.val) (passive (M+1) e.val) x v := by
    refine pad_passive (passive_mono M e.val) (passive_disjoint e) ?_
    rw [show passive M e.val ∪ activeAt e.val = support M from passive_union ⟨e.val,he⟩]
    exact hoff
  rw [← hstamp] at hpad
  unfold stoppedInput at hstop
  dsimp only at hstop
  erw [c.before.activeChart_eq hz ⟨e.val,he⟩ i,hq,c.prefix_axis he i,
    c.prefix_axis he j,← hstamp,ht] at hstop
  exact ⟨y,w,S,hstop.pad hp.band.window hpad hvs⟩


theorem BoxInputs.padded
    (h : c.BoxInputs a R α β E b C T u m d ψ ω δ η U ε τ B Y₀)
    (hz : c.before.Matches z) (hs : c.before.Small α z)
    (he : e.val < M) (hj : j.val = i.val+1)
    (henergy : |c.before.energyAt z (c.stamp e i) - E| ≤ ψ)
    (ht : τ' (c.stamp e i) = τ (c.stamp e i))
    (hq : z.1 ⟨e.val,he⟩ i = B.Y₀ e i)
    (hc : c.before.Companion a R β C E ω δ η U ε (fun _ => T) τ' (fun _ => u) (fun _ => m)
      z ⟨e.val,he⟩ i j x v D) :
    ∃ f g, ∀ t : B.box,
      c.TrialInput a R β E b C T u m d ψ ω δ η U ε τ t.val e i j
        (Y₀ e i) (t.val.1 e i) f g ∧
      c.TrialInput a R β E b C T u m d ψ ω δ η U ε τ t.val e i j
        (Y₀ e i) (B.Y₀ e i) f g ∧
      c.OldInput c.before a R β E b C T u m d ψ ω δ η U ε τ z e i j
        (Y₀ e i) (t.val.1 e i) f g ∧
      c.OldInput c.before a R β E b C T u m d ψ ω δ η U ε τ z e i j
        (Y₀ e i) (B.Y₀ e i) f g ∧
      ∃ y w S, c.OldStop a R β E C T u m ω δ η U ε τ z e i j (B.Y₀ e i) x v y w D S := by
  have hstamp : c.stamp e i = c.before.stamp ⟨e.val,he⟩ i := c.prefix_stamp ⟨e.val,he⟩ i
  obtain ⟨f,g,hfg⟩ := h.old rfl hz hs he hj hstamp henergy
  refine ⟨f,g,?_⟩
  intro t
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hfg t
  exact ⟨h₁,h₂,h₃,h₄,Companion.pad_old he hc hz ht h₄ hq⟩

end Kirchhoff.Unified.Stage.Restore.Clock
