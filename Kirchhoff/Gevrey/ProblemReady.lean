module

public import Kirchhoff.Gevrey.Standard
public import Kirchhoff.Gevrey.MeanTransferComplete
public import Kirchhoff.Gevrey.PhysicalBandOrbit
public import Kirchhoff.Gevrey.OrbitBandRegular
public import Kirchhoff.Gevrey.AlignedOrbit

@[expose] public section

/-!
# Removal of the two auxiliary cutoffs

This is a statement about every capped fixed point with admissible
parameters. In particular it applies both to the Brouwer witness and to
each fixed point of the remaining system. The common lower clipping
floor stays in place until the chronological selection argument.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Pattern

open Cascade Trial Trial.ArcTable MarkedFrames Filter
open Gluing (Pair)

variable {B : Box} {K J R N : ℕ} {w : ℕ → ℕ} {χ b M τ : ℝ}
  {p : Pattern B K} {he : Frequencies.Admissible R p.freq}
  {time : Active.Stops N w} {c : Table N w Pair → Table N w Pair}

structure Checked (p : Pattern B K) (he : Frequencies.Admissible R p.freq)
    (J : ℕ) (τ b : ℝ) (P : ClippedProblem N w) : Prop where
  prepared : P.Prepared he.embedding R B.a B.r (B.H J) (B.d/2) B.D B.β B.E b K
  bands : ∀ x : P.Run he.embedding R B.a B.β B.E b K,
    P.FitsModel p.route.model K he.embedding R B.a B.β B.E τ x
  represents : ∀ x : P.Run he.embedding R B.a B.β B.E b K,
    ∃ o : Orbit p, o.Standard b ∧ o.J = J ∧ o.R = R ∧
      (⟨w,N,P.phase x⟩ : Causal.Run) = Aligned.observe o

structure Reserve (p : Pattern B K) (J : ℕ) (χ b τ M : ℝ) : Prop where
  one : 1 ≤ M
  raw : ∀ l, Real.exp (B.ξ * B.H J l) * (2 * (M/b) * B.rad J l ^ 4) ≤ B.rad J l
  safe : ∀ o : Orbit p, o.J = J → o.Safe χ b M
  approx : ∀ o : Orbit p, o.J = J → PhysicalBand.Approx p.route K o.w o.transfer τ

theorem eventually_reserve (p : Pattern B K) (hf : ∀ᶠ o in Orbit.large p, o.FarBounds)
    (hχ : 0 < χ) (hb : 0 < b) (hτ : 0 < τ) :
    ∃ M : ℝ, ∀ᶠ J : ℕ in atTop, p.Reserve J χ b τ M := by
  obtain ⟨M,hM,hu⟩ := (PhysicalBand.regular_pattern p).uniform
  refine ⟨M,?_⟩
  filter_upwards [Scale.eventually_raw B M b,
    Orbit.eventually_iff.mp ((hu τ (χ*b) hτ (mul_pos hχ hb)).and hf)] with J hr hs
  refine ⟨hM,hr,?_,fun o ho => (hs o ho).1.2.2⟩
  intro o ho
  obtain ⟨⟨hp,hd,_⟩,hF⟩ := hs o ho
  exact ⟨hp.prefixBounds,hd,hF.clipping⟩


namespace Solved
variable (h : p.Solved he J χ b time c) (hR : Real.exp (4 * (J:ℝ)) ≤ R)
    (hN : 0 < N) (hw : Causal.Window K (B.base J) w)

include h hR hN hw

theorem erase (hχ : 0 < χ) (hb : 0 < b) (hb' : b ≤ 1) (hr : p.Reserve J χ b τ M)
    {x : Table N w Pair} (hx : p.Capped he J χ b time c x) :
    Clipping.Fixed b K (p.transfers he time) (p.factors he time) (MarkedFrames.selected p.route) c x ∧
    Clipping.Selected b K (p.transfers he time x) (p.factors he time x) (MarkedFrames.selected p.route)
      (c x) := by
  have hs := hr.safe (h.orbit hR hN hw hx) rfl
  exact hx.erase_of_band_far p.pos hχ hb hb' (hb'.trans hr.one)
    (fun j => Scale.rad_pos _ _ _ _ j) (selected_unit p.route)
    (PhysicalBand.divisors_ge p.route K (p.transfers he time x))
    (fixedTransfer_det B.β B.E (p.ω he) (σ B R) time x)
    hs.prefixes (h.external x hx.box) (Scale.one_le_far B J) hs.far hr.raw hs.defect

set_option maxHeartbeats 850000 in
theorem checked (hχ : 0 < χ) (hb : 0 < b) (hb' : b ≤ 1) (hr : p.Reserve J χ b τ M) :
    p.Checked he J τ b (p.problem he J time c) := by
  have he' {x : Table N w Pair} (hx : p.Capped he J χ b time c x) := h.erase hR hN hw hχ hb hb' hr hx
  refine ⟨⟨?_,rfl,selected_unit p.route,?_,?_⟩,?_,?_⟩
  · obtain ⟨x,hx⟩ := h.witness
    exact ⟨⟨x,hx.box,(he' hx).1⟩⟩
  · intro x
    exact (he' (h.capped x)).2
  · intro x
    exact h.control x.val x.property.1
  · intro x
    let o := h.orbit hR hN hw (h.capped x)
    exact (hr.approx o rfl).fitsTime (P := p.problem he J time c) (o := o) rfl rfl rfl rfl
  · intro x
    let o := h.orbit hR hN hw (h.capped x)
    refine ⟨o,⟨?_,?_,?_⟩,rfl,rfl,rfl⟩
    · exact h.initial x.val x.property.1 (fun _ _ hi => x.property.2.active hi)
    · exact x.property.2.external (he' (h.capped x)).2
    · exact x.property.2.value p.pos

#print axioms erase
#print axioms checked

end Solved

end Kirchhoff.Gevrey.Pattern
