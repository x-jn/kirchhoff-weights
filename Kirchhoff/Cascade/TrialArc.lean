module

public import Kirchhoff.Cascade.ShortArcs
public import Kirchhoff.Cascade.TrialSlots

@[expose] public section

/-!
# A designated short arc of a trial table

The offsets are the sums from the terminal table. Frequencies and the duration
are expressed in generation time. The input need not be matched with the
preceding arc.
-/

noncomputable section

namespace Kirchhoff.Cascade.TrialArc

open Trial ShortArcs Set Modal
open Gluing (Pair)

variable {N : ℕ} {w : ℕ → ℕ}

abbrev B (x : Table N w Pair) := Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x
abbrev G (x : Table N w Pair) := Data.terminal (ContinuousLinearMap.snd ℝ ℝ ℝ) x

/-- Active ideal arc started at the restriction of the trial chart. -/
def ideal (β E : ℝ) (x : Table N w Pair) (s : Node N w) (η : ↥(activeModes s) → ℝ) :=
  flow β η (Mark.restore β E 0 0 (activeMark s) (fun i => x s i.val))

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
    (localArc β E ω σ x s t).1 i ^ 2) - B x| ≤ ε
  hν : 0 < ν
  hνρ : ∀ k : ↥(activeModes s), ν ≤ rates ω σ s k.val

variable {β E H m T ν ε : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
  {x : Table N w Pair} {s : Node N w} {η : ↥(activeModes s) → ℝ}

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
    let f := localArc β E ω σ x s
    let g := ideal β E x s η
    let L := activeFactor β (ceiling β E) H T ((β + E + 3) / m)
    let Q := stopFactor β (ceiling β E) H T ((β + E + 3) / m) ν v
    0 < Mark.margin β E (B x) (G x) (markMode s) (x s) ∧
    ∃ t ∈ Ioo (τ-r) (τ+r), (f t).1 k.val = 0 ∧ v / 2 ≤ (f t).2 k.val ∧
      |t - τ| ≤ L * ε / (ν * (v / 2)) ∧
      ‖restrict (activeModes s) (f t) - g τ‖ ≤ Q * ε ∧
      |Modal.coeff (β - B x) (f t) - Modal.coeff β (g τ)| ≤ (6 * (ceiling β E + 2) * Q + 1) * ε ∧
      (∀ u ∈ Icc 0 T, |Modal.coeff (β - B x) (f u) - Modal.coeff β (g u)| ≤
        (6 * (ceiling β E + 2) * L + 1) * ε) ∧
      ∀ u ∈ Icc (τ-r) (τ+r), (f u).1 k.val = 0 → u = t :=
  restored_stop (activeMark s) k (x s) h.hA h.hB h.hb h.hG h.hH h.hρ h.hρη
    h.hm h.hmargin h.hε h.hsmall h.hx h.hv h.hfreeze h.hν (h.hνρ k) hv₀ hr hwin
    hclose hsm hg hvel

/-- Uniform control of the full coefficient on an outgoing arc. This
also applies to a passive label arbitrarily far from the active band. -/
structure Control (β E H T : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) : Prop where
  hb : β / 2 ≤ β - B x
  hbβ : β - B x ≤ β
  hρ : ∀ i : Mode N, 0 < rates ω σ s i
  he : energy (β - B x) (inputState β E x s) ≤ ceiling β E
  hH : ∀ i ∉ (activeModes s)ᶜ, |rates ω σ s i| ≤ H
  hw : W (β - B x) (rates ω σ s) (activeModes s)ᶜ (inputState β E x s) *
    Real.exp (K (β / 2) (ceiling β E) H * T) < 1

end Kirchhoff.Cascade.TrialArc
