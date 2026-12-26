module

public import Kirchhoff.Gevrey.OrbitLocalInput
public import Kirchhoff.Gevrey.StationaryOrbitLocal
public import Kirchhoff.Gevrey.IdealTaylor

@[expose] public section

/-!
# Two consecutive ideal returns about one limiting mark

Two neighboring inputs on a deep half use the same nominal map and
the same clock, at different points. The strict Taylor estimate is on
their difference, so its cost is proportional to the active increment.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Stationary

open Cascade Trial Filter
open EdgeTypes (kind I S kind_card)
open Gluing (Pair)

variable {B : Box} {K : ℕ} {p : Pattern B K}

variable {L r δ : ℝ}

private theorem same_half {N : ℕ} {w : ℕ → ℕ} {s t : Node N w}
    (h : Step s t) (hc : chart s = chart t) (hs : 0 < Trial.depth s) (ht : 0 < Trial.depth t) :
    ((Wiring.time s).val < 0 ∧ (Wiring.time t).val < 0 ∧ index s ≤ w (edge s)) ∨
    (0 < (Wiring.time s).val ∧ 0 < (Wiring.time t).val ∧ ¬ index s ≤ w (edge s)) := by
  rw [chart, chart, ← h.1] at hc
  rw [Trial.depth] at hs
  rw [Trial.depth, ← h.1] at ht
  rw [Wiring.index_time, Wiring.index_time, ← h.1]
  split_ifs at hc hs ht <;> omega

private theorem cut_eq (p : Pattern B K) (k : EdgeTypes.K p.p Bool) {i j : ℤ}
    (h : Cut.tag i = Cut.tag j) :
    p.idealTime k i = p.idealTime k j ∧ p.familyMap k i = p.familyMap k j := by
  constructor
  · funext x
    unfold Pattern.idealTime
    rw [h]
  · funext x
    unfold Pattern.familyMap EdgeSampling.maps Cut.F
    rw [h]

/-- Both estimates are obtained with the limiting Jacobian on this
half-stay. The derivative restricted to the internal slot is exact. -/
theorem ideal_internal (o : Orbit p) {s t : Node o.N o.w}
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (h : p.IdealTaylor L r δ)
    (hst : Step s t) (hc : chart s = chart t)
    (ds : 0 < Trial.depth s) (dt : 0 < Trial.depth t)
    (hs : ‖retained o s - center o s‖ ≤ r) (ht : ‖retained o t - center o t‖ ≤ r) :
    |p.nominal o.x s - p.nominal o.x t| ≤ L * activeCost o s t ∧
    ‖(nominalCore o t - nominalCore o s) - period o s (inner o t - inner o s)‖ ≤
      δ * activeCost o s t := by
  obtain ⟨e,i⟩ := s
  obtain ⟨f,j⟩ := t
  have he : e = f := Fin.ext hst.1
  subst f
  let s : Node o.N o.w := ⟨e,i⟩
  let t : Node o.N o.w := ⟨e,j⟩
  let k := kind p.p p.tag e
  let a := (Wiring.time s).val
  let b := (Wiring.time t).val
  let x := retained o s
  let y := retained o t
  let A := (if index s ≤ o.w (edge s) then p.leftJac else p.rightJac) k
  have hsame : SectionEstimate (p.idealTime k a) (p.familyMap k a) A (center o s) L r δ ∧
      center o t = center o s ∧ Cut.tag a = Cut.tag b := by
    rcases same_half (s := s) (t := t) hst hc ds dt with ⟨ha,hb,hle⟩ | ⟨ha,hb,hle⟩
    · refine ⟨?_, ?_, (Cut.tag_left ha).trans (Cut.tag_left hb).symm⟩
      · unfold center A
        rw [ite_eq_left hle, ite_eq_left ha.le]
        exact h.left k _ ha
      · unfold center
        rw [ite_eq_left hb.le, ite_eq_left ha.le]
    · refine ⟨?_, ?_, (Cut.tag_right ha).trans (Cut.tag_right hb).symm⟩
      · unfold center A
        rw [ite_eq_right hle, ite_eq_right ha.not_ge]
        exact h.right k _ ha
      · unfold center
        rw [ite_eq_right hb.not_ge, ite_eq_right ha.not_ge]
  obtain ⟨hest,hcenter,htag⟩ := hsame
  obtain ⟨hclock,hmap⟩ := cut_eq p k htag
  have hx : ‖x - center o s‖ ≤ r := hs
  have hy : ‖y - center o s‖ ≤ r := by rw [← hcenter]; exact ht
  have hxy : ‖y - x‖ ≤ activeCost o s t := retained_change o hc
  constructor
  · change |p.idealTime k a x - p.idealTime k b y| ≤ _
    rw [← hclock]
    exact (hest.time hx hy).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_rev x y).le.trans hxy) hL)
  · have hp : period o s (inner o t - inner o s) = A (y - x) (I k) := by
      rw [inner_eq_input, inner_eq_input]
      exact period_apply o s (y - x)
    change ‖p.familyMap k b y (I k) - p.familyMap k a x (I k) -
      period o s (inner o t - inner o s)‖ ≤ _
    rw [← hmap, hp]
    have hstrict := (hest.strict hy hx).trans (mul_le_mul_of_nonneg_left hxy hδ)
    exact (norm_le_pi_norm (p.familyMap k a y - p.familyMap k a x - A (y-x)) (I k)).trans hstrict

#print axioms ideal_internal

end Kirchhoff.Gevrey.Stationary
