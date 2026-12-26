module

public import Kirchhoff.Cascade.TrialArc
public import Kirchhoff.Cascade.TrialMargin
public import Kirchhoff.Gevrey.FixedArcsData

@[expose] public section

/-!
# Fixed-energy trial arcs

Specialization of the short-arc energy, comparison and crossing lemmas to an
autonomous system with no offset. The passive labels all remain in the flow,
including labels of the final generation. Only the active frequencies need
an upper bound independent of the cutoff.

Adapted from Jianuo Xu, Cascade/TrialArc, TrialArcBounds and TrialMargin,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Gevrey.ShortFixed

open Kirchhoff.Cascade
open Trial ShortArcs Set Modal
open Trial.ArcTable (fixedInput fixedArc)
open TrialArc (ideal)
open Gluing (Pair slot)

variable {N : ℕ} {w : ℕ → ℕ}

/-- These constants specialize the offset arguments of the short-arc comparison. -/
abbrev B (_ : Table N w Pair) : ℝ := 0
abbrev G (_ : Table N w Pair) : ℝ := 0

/-- Estimates at a trial node and in its outgoing flow. The bound `H` is
only imposed on active rates. The full flow uses every rate. -/
structure Estimates (β E H m T ν ε : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) (η : ↥(activeModes s) → ℝ) : Prop where
  hA : (activeModes s).card ≤ 3
  hB : 0 ≤ B x
  hb : B x ≤ β
  hG : G x ≤ 1
  hH : 0 ≤ H
  hρ : ∀ i ∈ activeModes s, |rates ω σ s i| ≤ H
  hρη : ∀ i : ↥(activeModes s), |rates ω σ s i.val - η i| ≤ ε
  hm : 0 < m
  hmargin : m ^ 2 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => x s i.val)
  hε : ε ≤ 1
  hsmall : (β + E + 3) * ε ≤ m ^ 2 / 2
  hx : |(∑ i ∈ (activeModes s)ᶜ, (x s i).1 ^ 2) - B x| ≤ ε
  hv : |(∑ i ∈ (activeModes s)ᶜ, (x s i).2 ^ 2) - G x| ≤ ε
  hfreeze : ∀ t ∈ Icc 0 T, |(∑ i ∈ (activeModes s)ᶜ,
    (fixedArc β E ω σ x s t).1 i ^ 2) - B x| ≤ ε
  hν : 0 < ν
  hνρ : ∀ k : ↥(activeModes s), ν ≤ rates ω σ s k.val

variable {β E H m T ν ε : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
  {x : Table N w Pair} {s : Node N w} {η : ↥(activeModes s) → ℝ}

theorem Estimates.freeze_model (h : Estimates β E H m T ν ε ω σ x s η) :
    ∀ t ∈ Icc 0 T, |(∑ i ∈ (activeModes s)ᶜ,
      (flow (β - B x) (rates ω σ s) (fixedInput β E x s) t).1 i ^ 2) - B x| ≤ ε := by
  simpa only [B, sub_zero, fixedArc] using h.hfreeze

theorem Estimates.positive (h : Estimates β E H m T ν ε ω σ x s η) :
    0 < Mark.margin β E (B x) (G x) (markMode s) (x s) :=
  (restore_bound (activeMark s) (x s) (h.hB.trans h.hb) h.hm h.hmargin
    h.hε h.hsmall h.hx h.hv).1


/-- An ideal transverse passage across the target section gives one unique
crossing by the full trial flow, with errors at the returned time and on
the whole common time interval. -/
theorem Estimates.stop (h : Estimates β E H m T ν ε ω σ x s η)
    {v τ r : ℝ} (k : ↥(activeModes s)) (hv₀ : 0 < v)
    (hr : 0 ≤ r) (hwin : Icc (τ-r) (τ+r) ⊆ Icc 0 T)
    (hclose : activeFactor β (ceiling β E) H T ((β + E + 3) / m) * ε ≤ v / 2)
    (hsm : activeFactor β (ceiling β E) H T ((β + E + 3) / m) * ε < ν * (v / 2) * r)
    (hg : (ideal β E x s η τ).1 k = 0)
    (hvel : ∀ t ∈ Icc (τ-r) (τ+r), v ≤ (ideal β E x s η t).2 k) :
    let f := fixedArc β E ω σ x s
    let g := ideal β E x s η
    let L := activeFactor β (ceiling β E) H T ((β + E + 3) / m)
    let Q := stopFactor β (ceiling β E) H T ((β + E + 3) / m) ν v
    0 < Mark.margin β E (B x) (G x) (markMode s) (x s) ∧
    ∃ t ∈ Ioo (τ-r) (τ+r), (f t).1 k.val = 0 ∧ v / 2 ≤ (f t).2 k.val ∧
      |t - τ| ≤ L * ε / (ν * (v / 2)) ∧
      ‖restrict (activeModes s) (f t) - g τ‖ ≤ Q * ε ∧
      |Modal.coeff β (f t) - Modal.coeff β (g τ)| ≤ (6 * (ceiling β E + 2) * Q + 1) * ε ∧
      (∀ u ∈ Icc 0 T, |Modal.coeff β (f u) - Modal.coeff β (g u)| ≤
        (6 * (ceiling β E + 2) * L + 1) * ε) ∧
      ∀ u ∈ Icc (τ-r) (τ+r), (f u).1 k.val = 0 → u = t := by
  simpa only [B, G, sub_zero, fixedArc, fixedInput, Gluing.restore, ideal, activeMark_val] using
    restored_stop (activeMark s) k (x s) h.hA h.hB h.hb h.hG h.hH h.hρ h.hρη
      h.hm h.hmargin h.hε h.hsmall h.hx h.hv h.freeze_model h.hν (h.hνρ k) hv₀ hr hwin
      hclose hsm hg hvel

/-- Uniform control of the full coefficient on an outgoing arc. This
also applies to a passive label arbitrarily far from the active band. -/
structure Control (β E H T : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) : Prop where
  hb : β / 2 ≤ β
  hbβ : β ≤ β
  hρ : ∀ i : Mode N, 0 < rates ω σ s i
  he : energy β (fixedInput β E x s) ≤ ceiling β E
  hH : ∀ i ∉ (activeModes s)ᶜ, |rates ω σ s i| ≤ H
  hw : W β (rates ω σ s) (activeModes s)ᶜ (fixedInput β E x s) *
    Real.exp (K (β / 2) (ceiling β E) H * T) < 1

variable {D : Data N w Pair}

theorem fixedInput_slot (β E : ℝ) (x : Table N w Pair) (s : Node N w)
    (i : Mode N) (hi : i ∉ activeModes s) :
    slot (fixedInput β E x s) i = x s i := by
  apply Gluing.slot_restore
  rintro rfl
  exact hi (activeMark s).property

theorem fixedInput_passive (hx : x ∈ D.box) (β E : ℝ) (s : Node N w)
    (i : Mode N) (hi : i ∉ activeModes s) :
    ‖pair (fixedInput β E x s) i‖ ≤ 2 * D.R i.val.1 := by
  have he : pair (fixedInput β E x s) i = pair (inputState β E x s) i := by
    have hh := (fixedInput_slot β E x s i hi).trans (input_slot β E x s i hi).symm
    unfold pair
    rw [show (fixedInput β E x s).1 i = (inputState β E x s).1 i from congrArg Prod.fst hh,
        show (fixedInput β E x s).2 i = (inputState β E x s).2 i from congrArg Prod.snd hh]
  rw [he]
  exact Data.passive_pair hx β E s i hi

theorem Estimates.energy_eq (h : Estimates β E H m T ν ε ω σ x s η) :
    energy β (fixedInput β E x s) = E :=
  ideal_energy h.positive.le

theorem Estimates.energy_le (h : Estimates β E H m T ν ε ω σ x s η) :
    energy β (fixedInput β E x s) ≤ ceiling β E := by
  rw [h.energy_eq, ceiling]
  linarith [sq_nonneg β]

/-- Quantitative recovery of the omitted velocity and initial active state. -/
theorem Estimates.start (h : Estimates β E H m T ν ε ω σ x s η) :
    m / 2 < (fixedInput β E x s).2 (markMode s) ∧
    ‖restrict (activeModes s) (fixedInput β E x s) -
      Mark.restore β E 0 0 (activeMark s) (fun i => x s i.val)‖ ≤
      (β + E + 3) / m * ε :=
  (restore_bound (activeMark s) (x s) (h.hB.trans h.hb) h.hm h.hmargin
    h.hε h.hsmall h.hx h.hv).2

/-- Comparison holds for the entire active solution at equal times, in
addition to the estimate at the variable stopping time. -/
theorem Estimates.active (h : Estimates β E H m T ν ε ω σ x s η)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let f := fixedArc β E ω σ x s t
    let g := ideal β E x s η t
    let A := activeFactor β (ceiling β E) H T ((β + E + 3) / m)
    ‖restrict (activeModes s) f - g‖ ≤ A * ε ∧
    |Modal.coeff β f - Modal.coeff β g| ≤ (6 * (ceiling β E + 2) * A + 1) * ε := by
  have he := restored_energy_le h.hB h.hb h.hG h.positive.le
  have he' := (ideal_energy ((sq_nonneg m).trans h.hmargin)).le.trans
    (show E ≤ ceiling β E by unfold ceiling; linarith [sq_nonneg β])
  simpa only [B, G, sub_zero, fixedArc, fixedInput, Gluing.restore, ideal, activeMark_val] using
    active_comparison h.hA h.hB h.hb he he' h.hH h.hρ
      ((abs_nonneg _).trans h.hx) h.hρη h.freeze_model h.start.2 ht

/-- Both the phase norm and the change of a passive phase are controlled
by the prescribed radius, even at an interior time. -/
theorem Control.passive (h : Control β E H T ω σ x s)
    (hβ : 0 < β) (hx : x ∈ D.box) {i : Mode N} (hi : i ∉ activeModes s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let f := fixedArc β E ω σ x s t
    let g := growth (β / 2) β (ceiling β E) H T
    ‖pair f i‖ ≤ 2 * g * D.R i.val.1 ∧
    ‖pair f i - pair (fixedInput β E x s) i‖ ≤
      (2 * (β + ceiling β E + 2) * T * g) * rates ω σ s i * D.R i.val.1 := by
  have hμ := half_pos hβ
  have hp := fixedInput_passive hx β E s i hi
  have hstep := pair_variation hμ h.hb h.hbβ h.he h.hH h.hw i hp ht
  rw [abs_of_pos (h.hρ i)] at hstep
  exact ⟨(pair_bound hμ h.hb h.hbβ h.he h.hH h.hw i hp ht).trans_eq (by ring),
    hstep.trans_eq (by ring)⟩

/-- First and second derivatives of the common coefficient on each
independently started trial arc. -/
theorem Control.coefficient (h : Control β E H T ω σ x s)
    (hβ : 0 < β) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let f := fixedArc β E ω σ x s t
    let c := Modal.coeff β f
    β / 2 ≤ c ∧ c ≤ β + ceiling β E + 1 ∧
    |dc (rates ω σ s) f| ≤ M (β / 2) (ceiling β E) H ∧
    |ddc β (rates ω σ s) f| ≤ 2 * ShortArcs.J (ceiling β E) H :=
  coefficient_bounds (half_pos hβ) h.hb h.hbβ h.he h.hH h.hw ht

#print axioms Estimates.stop
#print axioms Estimates.active
#print axioms Control.passive
#print axioms Control.coefficient

end Kirchhoff.Gevrey.ShortFixed
