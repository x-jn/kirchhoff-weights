module

public import Unified.RestoreGates

@[expose] public section

/-!
# Comparison of the flat signed input with the nominal active arc

Only the active pairs are taken from the nominal arc. The passive
contribution to the missing flat velocity is estimated with the
fourth moment of the complete finite trial.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Arcs

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {β H T E s b ψ r τ u m κ : ℝ} {W L ρ d η : Label → ℝ}
  {ε : ℕ → ℝ} {z : c.Path} {e : Fin M} {i j : c.Time e}
  {ξ : Modal.Mark.Chart ↥(activeAt e.val)} {f g : Label → ℝ → ℝ}

theorem flat_reference
    (hp : Band (passive M e.val) (activeAt e.val) β H T r W L ρ d η)
    (hn : Near (passive M e.val) (activeAt e.val) W
      (c.posAt β ε z (c.stamp e i)) (c.velAt β ε z (c.stamp e i))
      E (c.energyAt z (c.stamp e i)) r ψ (c.inputAxis e i) (c.activeChart z e i) ξ)
    (hε : |ε (c.stamp e i)| = 1) (hE : 0 ≤ E) (hb : 0 < b)
    (hr : Radius β E b H T u m ψ)
    (h : Reference (activeAt e.val) β H T E (ε (c.stamp e i)) b τ u κ m η f g
      (c.inputAxis e i) (c.inputAxis e j) ξ)
    (l : ↥(activeAt e.val)) :
    ‖c.state β ε z (c.stamp e i) l.val - (f l.val 0,g l.val 0)‖ ≤
      entrySize β E b * (3*ψ + 2*ψ) := by
  have hs := hn.slice hp hε hE hb hr
  have ho := hn.room hp hr
  have hd : ∀ l, l ≠ c.inputAxis e i → ‖c.activeChart z e i l - ξ l‖ ≤ 2*ψ :=
    fun l hl => (hn.active l hl).trans (by linarith only [hr.pos])
  have ha := h.near hp hs ho hd
  have hb' : b^2 ≤ Modal.Mark.margin β E 0 0 (c.inputAxis e i) ξ := by
    linarith only [h.margin,sq_nonneg b]
  obtain ⟨_,hx,hv⟩ := hs.bounds hp
  have he := section_entry (by simpa using hp.card) hs.sign hp.window.beta.le hE hb
    ho.positive.le hs.one hs.small ha hb' hd hx hv
  have hg := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he.fit he.gap')
  rw [← mul_add,← h.initial] at hg
  have ht := hg.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hn.input hp.lower hp.window.scale hr.one).2 le_rfl)
    (zero_le_one.trans (entrySize_bounds hp.window.beta.le hE hb).1))
  rw [← c.input_pair β ε z e i l]
  have hpair {x y : Modal.State ↥(activeAt e.val)} {K : ℝ} (hxy : ‖x-y‖ ≤ K) :
      ‖(x.1 l,x.2 l) - (y.1 l,y.2 l)‖ ≤ K := by
    have hu := Cascade.ShortArcs.coords_le (x-y) l
    exact amp_le (hu.1.trans hxy) (hu.2.trans hxy)
  exact hpair ht

end Kirchhoff.Unified.Stage.Restore.Clock
