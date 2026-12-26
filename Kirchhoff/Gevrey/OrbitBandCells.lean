module

public import Kirchhoff.Gevrey.PhysicalBandRegular
public import Kirchhoff.Gevrey.ShortFixedBand
public import Kirchhoff.Gevrey.ScaleTol
public import Kirchhoff.Gevrey.DuhamelTrial
public import Kirchhoff.Gevrey.StationaryNodes
public import Kirchhoff.Gevrey.StationaryVariation

@[expose] public section

/-!
# Return cells and neighboring physical transfers

The flight is included in the comparison with the reference. On the
outgoing side the adjugate and reversal preserve the difference norm.
-/

noncomputable section

namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Cascade.Trial Cascade.Directions Filter Set
open Stationary (atNode mark pairSource pairSource_spec)

variable {B : Box} {K : ℕ} {p : Pattern B K}

theorem cells (p : Pattern B K) : Cells p := by
  intro ε hε
  filter_upwards [Orbit.eventually_cellComparison p, (Orbit.tendsto_J p).eventually
    (Scale.eventually_eps (Far.cellFactor B.β B.E B.a B.L B.U B.D B.d B.d K) hε)]
    with o hc hu s t hst i hi
  have hlt : index s < Trial.length o.w (edge s) := by
    have hk := index_le t
    rw [← hst.1, hst.2] at hk
    exact hk
  exact (hc _ (edge_lt s) i hi _ hlt).trans hu

abbrev nodeMatrix (o : Orbit p) (i : Mode o.N) (s : Node o.N o.w) : Op :=
  ofPairOp (o.transfer (stamp s) i).toContinuousLinearMap

abbrev coefficient (o : Orbit p) (s : Node o.N o.w) :=
  Duhamel.profile B.β B.E o.ω o.σ o.x s

def pairFactor (B : Box) (K : ℕ) : ℝ :=
  4 * |Duhamel.lip (Duhamel.trialConstant B.β B.E (Far.activeMax B.a B.U)) B.D| *
    (3 * B.U / 2 * B.a^K)

theorem pairFactor_nonneg (B : Box) (K : ℕ) : 0 ≤ pairFactor B K := by
  have hu := B.hU
  have ha := B.ha₀
  unfold pairFactor
  positivity

/-- Both transfers use the same rate since the two steps share an edge.
The finite band makes the upper frequency factor independent of the cutoff. -/
theorem transfer_diff (o : Orbit p) {s t u : Node o.N o.w} (hst : Step s t) (htu : Step t u)
    {δ : ℝ} (hc : ∀ q ∈ Icc 0 B.D, |coefficient o s q - coefficient o t q| ≤ δ)
    (ht : |o.time s - o.time t| ≤ δ) (i : Mode o.N) (hi : edge s ∈ bands K i.val) :
    ‖nodeMatrix o i s - nodeMatrix o i t‖ ≤ pairFactor B K * δ := by
  let M := Duhamel.trialConstant B.β B.E (Far.activeMax B.a B.U)
  have hs := Duhamel.trial_control (o.short.bounds s).control B.hβ.1 B.hD.le
  have ht' := Duhamel.trial_control (o.short.bounds t).control B.hβ.1 B.hD.le
  have hρ := ((o.short.bounds s).control.hρ i).le
  have hu : rates o.ω o.σ s i ≤ 3 * B.U / 2 * B.a^K :=
    (le_abs_self _).trans (Trial.passive_rates o.he B.ha.le B.hL B.hU p.bounds hi).1
  have he : rates o.ω o.σ s i = rates o.ω o.σ t i := by rw [rates, rates, gen, gen, hst.1]
  have htime {v z : Node o.N o.w} (hvz : Step v z) : o.time v ∈ Icc 0 B.D := by
    have h := (o.short.flight v z hvz).duration
    exact ⟨(half_pos B.hd).le.trans h.1, h.2⟩
  have h := (Duhamel.trial_transfer_diff (time := fun _ => o.time) (time' := fun _ => o.time)
    hst htu hs ht' hc hρ he (htime hst) (htime htu)).1
  have hδ := (abs_nonneg _).trans ht
  have hM : 0 ≤ Duhamel.lip M B.D := Duhamel.lip_nonneg (zero_le_one.trans hs.one) _
  refine (Duhamel.euclidean_diff _ _).trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
  calc
    _ ≤ 2 * (|Duhamel.lip M B.D| * (3 * B.U / 2 * B.a^K) * (δ + δ)) := by
      have ha := B.ha₀
      have hU := B.hU
      gcongr
      exact le_abs_self _
    _ = pairFactor B K * δ := by unfold pairFactor M; ring

def halfIndex {n : ℕ} (e : Fin (4*n)) (out : Bool) : ℕ :=
  if out then 2 * e.val else 2 * e.val + 1

theorem halfIndex_div {n : ℕ} (e : Fin (4*n)) (out : Bool) : halfIndex e out / 2 = e.val := by
  unfold halfIndex
  split <;> omega

theorem halfIndex_mark {n : ℕ} (e : Fin (4*n)) (out : Bool) :
    halfMark (halfIndex e out) = mark e out := by
  unfold halfMark halfIndex mark
  split <;> omega

/-- The two cut depths give consecutive chronological sources, in opposite
order on the outgoing side. No pair crosses the flight. -/
theorem observed_pair (o : Orbit p) (i : Mode o.N) (e : Fin (4*o.N)) (out : Bool)
    {j : ℕ} (hj : j+1 < o.w (mark e out)) :
    let k := pairSource out (o.w (mark e out)) j
    let A := (observed o i (halfIndex e out)).A
    ‖A j - A (j+1)‖ =
      ‖nodeMatrix o i (atNode o.w e out k) -
        nodeMatrix o i (atNode o.w e out (k+1))‖ := by
  have h₁ := (pairSource_spec hj out).1
  dsimp only [nodeMatrix, stamp]
  rw [Stationary.index_at (Nat.lt_of_succ_lt h₁).le, Stationary.index_at h₁.le,
    Stationary.edge_at, Stationary.edge_at]
  cases out
  · simp only [observed, halfIndex, Bool.false_eq_true, ite_false,
      A_odd, factors, pairSource, Nat.add_assoc]
  · simp only [observed, halfIndex, ite_true, A_even, norm_adjugate_sub, factors, pairSource]
    rw [norm_sub_rev]
    simp only [mark, ite_true] at hj ⊢
    rw [show o.w e.val - (j+1+1) = o.w e.val - 2 - j by omega,
      show o.w e.val - (j+1) = o.w e.val - 2 - j + 1 by omega]

#print axioms cells
#print axioms transfer_diff
#print axioms observed_pair

end Kirchhoff.Gevrey.PhysicalBand
