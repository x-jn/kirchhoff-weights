module

public import Unified.RestoreEntries
public import Damping.ArcsPadding

@[expose] public section

/-!
# Reading both active inputs on the preceding passive data

At an old edge the old passive family vanishes outside its original
support. Padding the old data to the new support preserves the fourth
moment and the two effective parameters, even at a shared middle.
The reference arc still belongs to the longer clock.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Arcs
open Cascade.Directions (Pair)
open Damping.Waits (err)

variable {σ : Type} {p M : ℕ} [NeZero p]
    {c : Clock σ p (M+1)} {c' : Clock σ p M}
    {a R α β E b C T u m d ψ : ℝ} {ω δ : Label → ℝ}
    {η : ℕ → Label → ℝ} {U ε τ : ℕ → ℝ} {B : c.Box}
    {Y₀ : c.State} {z : c'.Path}

theorem passive_mono (M n : ℕ) : passive M n ⊆ passive (M+1) n := by
  intro l hl
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hl
  exact Finset.mem_sdiff.mpr ⟨mem_support.mpr (Nat.lt_succ_of_lt (mem_support.mp h₁)),h₂⟩

theorem pad_initial (β : ℝ) (ε : ℕ → ℝ) (z : c'.Path)
    (e : Fin M) (i : c'.Time e) :
    Pad (passive M e.val) (passive (M+1) e.val)
      (c'.posAt β ε z (c'.stamp e i)) (c'.velAt β ε z (c'.stamp e i)) := by
  refine ⟨passive_mono M e.val,?_⟩
  intro l hl ho
  have ha := (Finset.mem_sdiff.mp hl).2
  have h₁ : l ∉ support M := fun h => ho (Finset.mem_sdiff.mpr ⟨h,ha⟩)
  have h₂ : l ≠ c'.omitted (c'.stamp e i) := fun h => ha (h.symm ▸ (c'.inputAxis e i).property)
  have hz : c'.state β ε z (c'.stamp e i) l = 0 := by
    rw [state,sectionPair_other h₂,chart,c'.read_off _ h₁]
    rfl
  exact ⟨funext fun _ => congrArg Prod.fst hz, funext fun _ => congrArg Prod.snd hz⟩

abbrev OldInput (c : Clock σ p (M+1)) (c' : Clock σ p M)
    (a R β E b C T u m d ψ : ℝ) (ω δ : Label → ℝ)
    (η : ℕ → Label → ℝ) (U ε τ : ℕ → ℝ) (z : c'.Path)
    (e : Fin (M+1)) (i j : c.Time e) (x₀ x : c.Axis e → Pair) (f g : Label → ℝ → ℝ) :=
  let s := c.stamp e i
  Arc.Input (passive (M+1) e.val) (activeAt e.val) β E (c'.energyAt z s) C T b m u d ψ
    (err U R a (e.val/4)) (ε s) (τ s) (ε (s+1))
    (arcWeight a R e.val) (arcCost a R e.val)
    (fun l => ω l / c.unit a R s) (c.drag a R δ s) (η e.val)
    (c'.posAt β ε z s) (c'.velAt β ε z s) f g
    (c.inputAxis e i) (c.inputAxis e j)
    (ActiveSlots.pad (c.retainActive e i) x) (ActiveSlots.pad (c.retainActive e i) x₀)


theorem BoxInputs.old
    (h : c.BoxInputs a R α β E b C T u m d ψ ω δ η U ε τ B Y₀)
    (hshort : c'.short = c.short) (hz : c'.Matches z) (hs : c'.Small α z)
    {e : Fin (M+1)} (he : e.val < M)
    {i j : c.Time e} (hj : j.val = i.val+1)
    {i' : c'.Time ⟨e.val,he⟩} (ht : c.stamp e i = c'.stamp ⟨e.val,he⟩ i')
    (henergy : |c'.energyAt z (c.stamp e i) - E| ≤ ψ) :
    ∃ f g, ∀ t : B.box,
      c.TrialInput a R β E b C T u m d ψ ω δ η U ε τ t.val e i j
        (Y₀ e i) (t.val.1 e i) f g ∧
      c.TrialInput a R β E b C T u m d ψ ω δ η U ε τ t.val e i j
        (Y₀ e i) (B.Y₀ e i) f g ∧
      c.OldInput c' a R β E b C T u m d ψ ω δ η U ε τ z e i j
        (Y₀ e i) (t.val.1 e i) f g ∧
      c.OldInput c' a R β E b C T u m d ψ ω δ η U ε τ z e i j
        (Y₀ e i) (B.Y₀ e i) f g := by
  obtain ⟨f,g,hfg⟩ := h.inputs e i j hj
  have hm : inputFourth (passive (M+1) e.val) (arcWeight a R e.val)
      (c'.posAt β ε z (c.stamp e i)) (c'.velAt β ε z (c.stamp e i)) ≤ ψ^2 := by
    rw [ht]
    have ho := c'.passive_small β ε hz hs ⟨e.val,he⟩ i'
    rw [hshort] at ho
    have hp := pad_initial (c' := c') β ε z ⟨e.val,he⟩ i'
    exact (hp.quadratic _).trans_le (h.fourth.input ho)
  refine ⟨f,g,?_⟩
  intro t
  obtain ⟨ha,hb⟩ := hfg t
  exact ⟨ha,hb,
    ⟨ha.band,⟨ha.near.rate,henergy,hm,ha.near.active⟩,ha.ref,ha.sign,ha.lower⟩,
    ⟨hb.band,⟨hb.near.rate,henergy,hm,hb.near.active⟩,hb.ref,hb.sign,hb.lower⟩⟩

end Kirchhoff.Unified.Stage.Restore.Clock
