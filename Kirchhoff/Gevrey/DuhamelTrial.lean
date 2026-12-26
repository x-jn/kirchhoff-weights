module

public import Kirchhoff.Gevrey.DuhamelFeedback
public import Kirchhoff.Gevrey.ShortFixed
public import Kirchhoff.Gevrey.ArcStability

@[expose] public section

/-!
# Comparing fixed-energy trial arcs at different cutoffs

All passive sums are first reindexed on a common finite set of labels.
Absent labels have exactly zero data and hence zero trajectories in their
respective coefficients. No extension of either nonlinear system is needed.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Duhamel

open Set Cascade
open Cascade.Trial
open Cascade.Trial.ArcTable (fixedInput fixedArc fixedTransfer fixedTransfer_step)
open Cascade.PassiveTransfer (transfer)
open Cascade.Gluing (slot Pair)

variable {N N' L : ℕ} {w w' : ℕ → ℕ} {β E M T H δ ε D : ℝ}
    {x : Table N w Pair} {y : Table N' w' Pair}
    {ω : Mode N → ℝ} {ω' : Mode N' → ℝ} {σ σ' : ℕ → ℝ}
    {s t : Node N w} {s' t' : Node N' w'}

/-- A common set large enough to contain both truncations. -/
def passiveSet (L m : ℕ) : Finset (Mode L) :=
  Finset.univ.filter fun i => i.val ∉ activeAt m

@[simp] theorem mem_passiveSet {m : ℕ} {i : Mode L} :
    i ∈ passiveSet L m ↔ i.val ∉ activeAt m := by simp [passiveSet]

def extend (p : Mode N → Pair) (i : Label) : Pair :=
  if h : i.1 ≤ N then p (Trial.mode i h) else 0

@[simp] theorem extend_val (p : Mode N → Pair) (i : Mode N) : extend p i.val = p i := by
  rw [extend, dite_eq_left (mem_allLabels.mp i.property)]
  rfl

def padded (L : ℕ) (p : Mode N → Pair) (i : Mode L) : Pair := extend p i.val

@[simp] theorem padded_same (p : Mode N → Pair) (i : Mode N) : padded N p i = p i :=
  extend_val p i

theorem padded_bound {d : Data N w Pair} (hx : x ∈ d.box)
    (hR : ∀ l, 0 ≤ d.R l) {i : Mode L} (hi : i ∈ passiveSet L (edge s)) :
    ‖padded L (x s) i‖ ≤ d.R i.val.1 := by
  unfold padded extend
  split
  · have hp := mem_passiveSet.mp hi
    exact d.passive hx s _ hp
  · rw [norm_zero]
    exact hR _

theorem sum_passiveSet (L m : ℕ) (f : Label → ℝ) :
    ∑ i ∈ passiveSet L m, f i.val = ∑ i ∈ passiveLabels L m, f i := by
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact mem_passiveLabels.mpr ⟨mem_allLabels.mp i.property, mem_passiveSet.mp hi⟩
  · intro i _ j _ hij
    exact Subtype.ext hij
  · intro i hi
    obtain ⟨hr, hp⟩ := mem_passiveLabels.mp hi
    exact ⟨Trial.mode i hr, mem_passiveSet.mpr hp, rfl⟩
  · intro _ _
    rfl

theorem padded_sum (hL : N ≤ L) (s : Node N w) (p : Mode N → Pair)
    (P : Pair →L[ℝ] ℝ) :
    (∑ i ∈ passiveSet L (edge s), P (padded L p i) ^ 2) =
      ∑ i ∈ (activeModes s)ᶜ, P (p i) ^ 2 := by
  let f : Label → ℝ := fun i => P (extend p i) ^ 2
  have he : (∑ i ∈ passiveLabels N (edge s), f i) =
      ∑ i ∈ passiveLabels L (edge s), f i := by
    apply Finset.sum_subset
    · intro i hi
      obtain ⟨hn, hp⟩ := mem_passiveLabels.mp hi
      exact mem_passiveLabels.mpr ⟨hn.trans hL, hp⟩
    · intro i hi hj
      have hn : ¬i.1 ≤ N := fun h =>
        hj (mem_passiveLabels.mpr ⟨h, (mem_passiveLabels.mp hi).2⟩)
      simp [f, extend, hn]
  change (∑ i ∈ passiveSet L (edge s), f i.val) = _
  rw [sum_passiveSet, ← he, ← passive_sum s f]
  simp only [f, extend_val]

/-- Coefficient of the actual fixed-energy flow, at all times up to the
common horizon, including the two possibly different stopping times. -/
def profile (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) (u : ℝ) : ℝ :=
  Modal.coeff β (fixedArc β E ω σ x s u)

def positions (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) (u : ℝ) : ℝ :=
  ∑ i ∈ (activeModes s)ᶜ, (fixedArc β E ω σ x s u).1 i ^ 2

def trialConstant (β E H : ℝ) : ℝ :=
  Far.Arc.control (β / 2) β (ShortArcs.ceiling β E) H

theorem trial_control (h : ShortFixed.Control β E H T ω σ x s) (hβ : 0 < β)
    (hT : 0 ≤ T) :
    Control (trialConstant β E H) T (profile β E ω σ x s) := by
  let u : Far.Arc (Mode N) := ⟨rates ω σ s, fixedInput β E x s, T⟩
  have hv : Far.Arc.Valid (β/2) β (ShortArcs.ceiling β E) H T β u :=
    ⟨hT, le_rfl, h.hb, h.hbβ, h.hρ, h.he, (activeModes s)ᶜ, h.hH, h.hw⟩
  have heq : u.coeffAt β = profile β E ω σ x s := by
    funext t
    simp only [u, Far.Arc.coeffAt, profile, fixedArc]
  rw [← heq, trialConstant]
  exact control_of_valid hv (half_pos hβ)

theorem passive_slot (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) (u : ℝ) {i : Mode N}
    (hi : i ∉ activeModes s) :
    transfer (profile β E ω σ x s) (rates ω σ s i) 0 u (x s i) =
      slot (fixedArc β E ω σ x s u) i := by
  have h := transfer_slot β (rates ω σ s) (fixedInput β E x s) i u
  rw [ShortFixed.fixedInput_slot β E x s i hi] at h
  exact h

theorem passive_padded (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) (u : ℝ)
    {ρ : Label → ℝ} (hr : ∀ i, rates ω σ s i = ρ i.val)
    {i : Mode L} (hi : i ∈ passiveSet L (edge s)) :
    transfer (profile β E ω σ x s) (ρ i.val) 0 u (padded L (x s) i) =
      padded L (slot (fixedArc β E ω σ x s u)) i := by
  unfold padded extend
  by_cases hn : i.val.1 ≤ N
  · rw [dite_eq_left hn, dite_eq_left hn]
    have hp : Trial.mode i.val hn ∉ activeModes s := fun h =>
      (mem_passiveSet.mp hi) ((mem_activeModes _ _).mp h)
    have h := passive_slot β E ω σ x s u hp
    rw [hr] at h
    exact h
  · rw [dite_eq_right hn, dite_eq_right hn, map_zero]

theorem positions_eq (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) (u : ℝ) (hL : N ≤ L)
    {ρ : Label → ℝ} (hr : ∀ i, rates ω σ s i = ρ i.val) :
    positions β E ω σ x s u = ∑ i ∈ passiveSet L (edge s),
      (transfer (profile β E ω σ x s) (ρ i.val) 0 u (padded L (x s) i)).1 ^ 2 := by
  have hp := padded_sum hL s (slot (fixedArc β E ω σ x s u)) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  refine hp.symm.trans (Finset.sum_congr rfl ?_)
  intro i hi
  rw [passive_padded β E ω σ x s u hr hi]
  rfl

/-- The difference of the two initial passive energies, component by component.
The restored velocity is always active and has no effect on either sum. -/
theorem trial_initial (hL : N ≤ L) (hL' : N' ≤ L) (he : edge s = edge s')
    (R : Mode L → ℝ)
    (hx : ∀ i ∈ passiveSet L (edge s), ‖padded L (x s) i‖ ≤ R i)
    (hy : ∀ i ∈ passiveSet L (edge s), ‖padded L (y s') i‖ ≤ R i)
    (P : Pair →L[ℝ] ℝ) (hP : ∀ z, |P z| ≤ ‖z‖) :
    |(∑ i ∈ (activeModes s)ᶜ, P (x s i) ^ 2) -
      (∑ i ∈ (activeModes s')ᶜ, P (y s' i) ^ 2)| ≤
    2 * (∑ i ∈ passiveSet L (edge s), R i * ‖padded L (x s) i - padded L (y s') i‖) := by
  rw [← padded_sum hL s, ← padded_sum hL' s', ← he]
  exact initial_square_sum P hP _ _ _ R hx hy

set_option maxHeartbeats 500000 in
/-- Two nonlinear systems with different cutoffs give the exact passive
feedback predicate of the active-system comparison. -/
theorem trial_feedback (hL : N ≤ L) (hL' : N' ≤ L) (he : edge s = edge s')
    (hc : Control M T (profile β E ω σ x s)) (hd : Control M T (profile β E ω' σ' y s'))
    (ρ : Label → ℝ)
    (hr : ∀ i, rates ω σ s i = ρ i.val) (hr' : ∀ i, rates ω' σ' s' i = ρ i.val)
    (R : Mode L → ℝ)
    (hx : ∀ i ∈ passiveSet L (edge s), ‖padded L (x s) i‖ ≤ R i)
    (hy : ∀ i ∈ passiveSet L (edge s), ‖padded L (y s') i‖ ≤ R i)
    (hp : ∀ i ∈ passiveSet L (edge s), 0 ≤ ρ i.val)
    (hA : cost M T * (∑ i ∈ passiveSet L (edge s),
      R i * ‖padded L (x s) i - padded L (y s') i‖) ≤ ε * D)
    (hB : cost M T * (∑ i ∈ passiveSet L (edge s), ρ i.val * (R i)^2) ≤ ε) :
    ArcStability.Feedback T ε D (profile β E ω σ x s) (profile β E ω' σ' y s')
      (positions β E ω σ x s) (positions β E ω' σ' y s') := by
  intro U hU hδ u hu
  rw [positions_eq β E ω σ x s u hL hr, positions_eq β E ω' σ' y s' u hL' hr', ← he]
  exact hc.small_feedback hd (passiveSet L (edge s)) (fun i => ρ i.val)
    (padded L (x s)) (padded L (y s')) R hx hy hp hA hB U hU hδ u hu

/-- Full pair transfer at two stopped arcs, after packaging each arc as
an outgoing edge of its own finite trial system. -/
theorem trial_transfer_diff (h : Step s t) (h' : Step s' t')
    (hc : Control M T (profile β E ω σ x s)) (hd : Control M T (profile β E ω' σ' y s'))
    (hδ : ∀ u ∈ Icc 0 T, |profile β E ω σ x s u - profile β E ω' σ' y s' u| ≤ δ)
    {i : Mode N} {j : Mode N'} (hr : 0 ≤ rates ω σ s i)
    (heq : rates ω σ s i = rates ω' σ' s' j)
    {time : Table N w Pair → Node N w → ℝ} {time' : Table N' w' Pair → Node N' w' → ℝ}
    (hu : time x s ∈ Icc 0 T) (hu' : time' y s' ∈ Icc 0 T) :
    let A := fixedTransfer β E ω σ time x (stamp s) i
    let B := fixedTransfer β E ω' σ' time' y (stamp s') j
    let C := lip M T * rates ω σ s i * (δ + |time x s - time' y s'|)
    ‖A.toContinuousLinearMap - B.toContinuousLinearMap‖ ≤ C ∧
    ‖A.symm.toContinuousLinearMap - B.symm.toContinuousLinearMap‖ ≤ C := by
  dsimp only
  rw [fixedTransfer_step β E ω σ time x h i, fixedTransfer_step β E ω' σ' time' y h' j]
  exact Control.operator_diff (b := β) (b' := β) (η := rates ω σ s) (η' := rates ω' σ' s')
    (z := fixedInput β E x s) (z' := fixedInput β E y s') hc hd hδ hr heq hu hu'

end Kirchhoff.Gevrey.Duhamel
