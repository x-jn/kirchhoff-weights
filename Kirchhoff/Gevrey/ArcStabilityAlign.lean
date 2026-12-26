module

public import Kirchhoff.Gevrey.ArcStabilityData
public import Kirchhoff.Gevrey.ArcStabilityTrial
public import Kirchhoff.Gevrey.EventDiffLift

@[expose] public section

/-!
# Comparing labels and initial states across two cutoffs

The identification between active sets preserves the physical label. The
positive velocity supplied by the energy equation uses every passive slot.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ArcStability

open Cascade Trial Set Modal ShortArcs
open Cascade.ReturnResidual (reorder)

section Labels

variable {N M : ℕ} {w v : ℕ → ℕ} {s t : Node N w} {s' t' : Node M v}

/-- A label active on a given edge is present at every admissible cutoff. -/
def retag (he : edge s = edge s') (i : ↥(activeModes s)) : ↥(activeModes s') := by
  have hi := (mem_activeModes s i.val).mp i.property
  rw [he] at hi
  exact ⟨Trial.mode i.val.val (active_retained hi (edge_lt s')), (mem_activeModes _ _).mpr hi⟩

/-- The common system uses the ordering of the first trial. -/
def align (he : edge s = edge s') : ↥(activeModes s) ≃ ↥(activeModes s') where
  toFun := retag he
  invFun := retag he.symm
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem align_val (he : edge s = edge s') (i : ↥(activeModes s)) :
    (align he i).val.val = i.val.val := rfl

@[simp] theorem align_symm_val (he : edge s = edge s') (i : ↥(activeModes s')) :
    ((align he).symm i).val.val = i.val.val := rfl

theorem align_eq (he : edge s = edge s') {i : ↥(activeModes s)} {i' : ↥(activeModes s')}
    (hi : i.val.val = i'.val.val) : align he i = i' :=
  Subtype.ext (Subtype.ext hi)

theorem align_mark (he : edge s = edge s') (hc : chart s = chart s') :
    align he (activeMark s) = activeMark s' := by
  apply align_eq
  change omitted s = omitted s'
  rw [omitted, omitted, hc]

theorem align_target (he : edge s = edge s') (hc : chart t = chart t')
    (h : Step s t) (h' : Step s' t') : align he h.targetMark = h'.targetMark := by
  apply align_eq
  change omitted t = omitted t'
  rw [omitted, omitted, hc]

theorem align_ideal (he : edge s = edge s') (Ω : Label → ℝ) (a : ℝ) :
    Far.idealRates Ω a s ∘ (align he).symm = Far.idealRates Ω a s' := by
  funext i
  simp only [Function.comp_apply, Far.idealRates, align_symm_val, gen, he]

end Labels

variable {B : Box} {K : ℕ} {p : Pattern B K} {o o' : Orbit p}
  {s t : Node o.N o.w} {s' t' : Node o'.N o'.w}
  {ε D : ℝ}

abbrev actual (o : Orbit p) (s : Node o.N o.w) (u : ℝ) :=
  restrict (activeModes s) (o.arc s u)

abbrev ideal (o : Orbit p) (s : Node o.N o.w) :=
  TrialArc.ideal B.β B.E o.x s (Far.idealRates p.freq B.a s)

abbrev actualRate (o : Orbit p) (s : Node o.N o.w) (i : ↥(activeModes s)) :=
  Trial.rates o.ω o.σ s i.val

abbrev passiveX (o : Orbit p) (s : Node o.N o.w) :=
  ∑ i ∈ (activeModes s)ᶜ, (o.x s i).1 ^ 2

abbrev passiveV (o : Orbit p) (s : Node o.N o.w) :=
  ∑ i ∈ (activeModes s)ᶜ, (o.x s i).2 ^ 2

theorem align_rate (he : edge s = edge s') (hR : o.R = o'.R)
    (i : ↥(activeModes s)) : actualRate o' s' (align he i) = actualRate o s i := by
  rw [actualRate, actualRate, Duhamel.orbit_rate_eq, Duhamel.orbit_rate_eq,
    Duhamel.orbitRate, Duhamel.orbitRate, align_val, hR, gen, gen, he]

theorem active_card_bound {N : ℕ} {w : ℕ → ℕ} (s : Node N w) :
    Fintype.card ↥(activeModes s) ≤ 3 := by
  rw [Fintype.card_coe]
  exact activeModes_card s


theorem actual_zero (o : Orbit p) (s : Node o.N o.w) :
    actual o s 0 = EventDiff.lift B.β B.E (activeMark s) (fun i => o.x s i.val)
      (passiveX o s) (passiveV o s) := by
  rw [actual, Orbit.arc, ArcTable.fixedArc, Modal.flow_zero]
  exact EventDiff.restrict_restore _ _ _ (activeMark s) _

theorem ideal_zero (o : Orbit p) (s : Node o.N o.w) :
    ideal o s 0 = Mark.restore B.β B.E 0 0 (activeMark s) (fun i => o.x s i.val) :=
  Modal.flow_zero ..

theorem reorder_restore (he : edge s = edge s') (hc : chart s = chart s')
    (A G : ℝ) :
    reorder (align he) (Mark.restore B.β B.E A G (activeMark s')
      (fun i => o'.x s' i.val)) =
      Mark.restore B.β B.E A G (activeMark s) (fun i => o'.x s' (align he i).val) := by
  rw [← align_mark he hc]
  exact Trial.restore_equiv (align he) B.β B.E A G (activeMark s)
    (fun i => o'.x s' i.val)

/-- Recover the two actual starting states with the same distinguished
index and compare the error in that recovery against the ideal lifts. -/
theorem initial_comparison (he : edge s = edge s') (hc : chart s = chart s')
    (hd : ActiveDiff o o' s s' D) (hD : 0 ≤ D) (hε : ε ≤ 1)
    (hsmall : (B.β+B.E+3)*ε ≤ B.d^2/2)
    (he₁ : Scale.eps o.J ^ 2 ≤ ε) (he₂ : Scale.eps o'.J ^ 2 ≤ ε)
    (hfb : Duhamel.Comparison B.β B.E B.D ε D o.ω o'.ω o.σ o'.σ o.x o'.x s s') :
    ‖actual o s 0 - reorder (align he) (actual o' s' 0)‖ ≤
      EventDiff.liftFactor B.β B.E B.d * D ∧
    ‖actual o s 0 - reorder (align he) (actual o' s' 0) -
      (ideal o s 0 - reorder (align he) (ideal o' s' 0))‖ ≤
      EventDiff.liftError B.β B.E B.d * ε * D := by
  let x : Mark.Chart ↥(activeModes s) := fun i => o.x s i.val
  let y : Mark.Chart ↥(activeModes s) := fun i => o'.x s' (align he i).val
  have h₁ := (o.short.bounds s).estimates
  have h₂ := (o'.short.bounds s').estimates
  have hx : B.d ^ 2 ≤ Mark.margin B.β B.E 0 0 (activeMark s) x := h₁.hmargin
  have hy : B.d ^ 2 ≤ Mark.margin B.β B.E 0 0 (activeMark s) y := by
    have h := h₂.hmargin
    rw [← align_mark he hc, Trial.margin_equiv] at h
    exact h
  have hd' (i : ↥(activeModes s)) (_ : i ≠ activeMark s) : ‖x i - y i‖ ≤ D :=
    hd i.val (align he i).val rfl ((mem_activeModes _ _).mp i.property)
  have hX : |passiveX o s| ≤ ε := by
    simpa only [ShortFixed.B, sub_zero] using h₁.hx.trans he₁
  have hV : |passiveV o s| ≤ ε := by
    simpa only [ShortFixed.G, sub_zero] using h₁.hv.trans he₁
  have hY : |passiveX o' s'| ≤ ε := by
    simpa only [ShortFixed.B, sub_zero] using h₂.hx.trans he₂
  have hW : |passiveV o' s'| ≤ ε := by
    simpa only [ShortFixed.G, sub_zero] using h₂.hv.trans he₂
  have h := EventDiff.lift_diff (active_card_bound s) B.hβ.1.le B.hE.1.le B.hd hD
    hε hsmall hx hy hd' hX hV hY hW hfb.position hfb.velocity
  rw [actual_zero, actual_zero, ideal_zero, ideal_zero]
  unfold EventDiff.lift
  rw [reorder_restore (o := o) (o' := o') he hc, reorder_restore (o := o) (o' := o') he hc]
  exact ⟨h.1, h.2.1⟩

end Kirchhoff.Gevrey.ArcStability
