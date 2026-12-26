module

public import Weights.ClusterAligned
public import Weights.ClusterClearance

@[expose] public section

/-!
# From a nominal active flight to a genuine packet crossing

All estimates are made on the full comparison interval, before choosing
a stopping time. The position and signed speed tests then hold on
the same gate for every trial and every correction in the tube.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Set MeasureTheory Cascade Weights.Cluster
open Damping.Arcs (Radius Reference Near entrySize)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r ε : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (a : c.PacketSystem D r ν) {H E b ψ s τ u m : ℝ} {L : ℕ → support M → ℝ}
  {z : c.Path} {κ : ℕ → Packets D r → ℝ} {g : Packets D r}
  {e : Fin M} {i j : c.Time e} {ξ : Modal.Mark.Chart ↥(activeAt e.val)}
  {W L₀ ρ d η : Label → ℝ} {f v : Label → ℝ → ℝ}

theorem near_reference
    (hw : (c.packetPath z κ).Window (ν := ν) (β := a.β) (T := a.T)
      (ρ := a.ρ) (c.marked a.start) c.N H L)
    (hq : Clearance H a.T a.β b ψ m r ε)
    (hj : j.val = i.val+1)
    (hθ : |a.θ (c.stamp e i)| = 1) (hE : 0 ≤ E) (hb : 0 < b) (hH : 2 ≤ H)
    (hr : Radius a.β E b H a.T u m ψ)
    (hp : Damping.Arcs.Band (passive M e.val) (activeAt e.val)
      a.β H a.T s W L₀ ρ d η)
    (hn : Near (passive M e.val) (activeAt e.val) W
      (c.posAt a.β a.θ z (c.stamp e i)) (c.velAt a.β a.θ z (c.stamp e i))
      E (c.energyAt z (c.stamp e i)) s ψ (c.inputAxis e i) (c.activeChart z e i) ξ)
    (h : Reference (activeAt e.val) a.β H a.T E (a.θ (c.stamp e i)) b τ u
      (a.θ (c.stamp e i+1)) m η f v (c.inputAxis e i) (c.inputAxis e j) ξ)
    (ht : |a.ρ (c.stamp e i)| ≤ 1)
    (hf : ∀ l ∈ activeAt e.val, a.labelRate (c.stamp e i) l = ρ l)
    (hd : ∀ l ∈ activeAt e.val, a.labelDrag (c.stamp e i) l = d l)
    (hz : ∀ l : support M, l.val ∉ activeAt e.val → ‖c.read (c.stamp e i) l.val z‖ ≤ ε l)
    (he : ∀ l, tolerance (r l) ≤ ε l)
    (hg : g ∈ Candidate.Tube D r) :
    let n := c.stamp e i
    |(a.marker z n g τ).1| < m * u ∧
    (∀ t ∈ Icc (τ-u) (τ+u), m ≤ a.θ (n+1) * (a.speed n * (a.marker z n g t).2)) ∧
    a.speed n * (3 * tolerance (r (c.marked a.start (n+1)))) ≤ m := by
  let n := c.stamp e i
  have hi : n < c.N := c.source_lt e hj
  have hs := hn.slice hp hθ hE hb hr
  have hm := h.near hp hs (hn.room hp hr)
    (fun l hl => (hn.active l hl).trans (by linarith only [hr.pos]))
  have hr' : (b/2)^2 + energyFactor a.β H * (∑ j, tolerance (r j)) ≤ c.margin a.β z n := by
    unfold n
    rw [c.margin_input a.β a.θ]
    exact le_trans (by linarith only [hq.energy] : _ ≤ b^2/2) (hs.available hp hm)
  have h₀ : (c.marked a.start n).val ∈ activeAt e.val := by
    rw [c.marked_val a.start hi.le]
    exact (c.inputAxis e i).property
  have h₁ : (c.marked a.start (n+1)).val = (c.inputAxis e j).val := by
    rw [c.marked_val a.start hi]
    change c.omitted (c.stamp e i+1) = c.omitted (c.stamp e j)
    rw [c.stamp_succ e hj]
  have hf' (l : Label) (hl : l ∈ activeAt e.val) : |a.labelRate n l| ≤ H := by
    rw [hf l hl]
    exact hp.freq l hl
  have hd' (l : Label) (hl : l ∈ activeAt e.val) : a.labelDrag n l ∈ Icc 0 H := by
    rw [hd l hl]
    exact ⟨hp.window.damp l (Finset.subset_union_right hl),
      (hp.damp l hl).trans (hn.rate.trans (hr.one.trans hp.window.one))⟩
  obtain ⟨hD,hD',hpair,hvel⟩ := alignLimit_bounds hr a.elastic hE hb a.time
  have ha (l : Label) (hl : l ∈ activeAt e.val) :
      |a.labelRate n l - η l| ≤ alignLimit a.β E b H a.T ψ := by
    rw [hf l hl]
    exact (hp.approx l hl).trans (hn.rate.trans hD)
  have hv (l : Label) (hl : l ∈ activeAt e.val) :
      a.labelDrag n l ≤ alignLimit a.β E b H a.T ψ := by
    rw [hd l hl]
    exact (hp.damp l hl).trans (hn.rate.trans hD)
  have hin (l : Label) (hl : l ∈ activeAt e.val) :
      ‖c.state a.β a.θ z n l - (f l 0,v l 0)‖ ≤ entrySize a.β E b * (3*ψ+2*ψ) :=
    flat_reference hp hn hθ hE hb hr h ⟨l,hl⟩
  obtain ⟨hact,halign⟩ := a.aligned hw hi hθ (show 0 < b/2 by positivity) hr'
    hg hH (active_subset e.isLt) hp.card h₀ ht hf' hd' hz he ha hv hin
    ((add_le_add hq.input le_rfl).trans hD') (hq.offset.trans hD)
  have hgate := gate_of_aligned hact h halign hpair hvel
  have hx (t : ℝ) : a.signalX z n g (c.inputAxis e j).val t = (a.marker z n g t).1 := by
    rw [← h₁,← a.marker_eq z g n t]
  have hy (t : ℝ) : a.signalV z n g (c.inputAxis e j).val t = (a.marker z n g t).2 := by
    rw [← h₁,← a.marker_eq z g n t]
  have hω : a.labelRate n (c.inputAxis e j).val = a.speed n :=
    by rw [← h₁,a.labelRate_marked]
  refine ⟨?_,?_,hq.velocity _ (by linarith only [hH]) ?_⟩
  · rw [← hx τ]
    exact hgate.1
  · intro t ht'
    rw [← hω,← hy t]
    exact hgate.2 t ht'
  rw [← hω]
  exact (le_abs_self _).trans (hf' _ (c.inputAxis e j).property)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
