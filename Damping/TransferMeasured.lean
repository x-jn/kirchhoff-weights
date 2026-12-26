module

public import Damping.TransferGuide
public import Damping.TransferSection
public import Damping.ArcsFrozen

@[expose] public section

/-!
# From a frozen reference comparison to the costs at the actual stops

The errors of rounding and of the entry states may have different
constants. The comparison uses the coefficient offset at the source
of each step. This prevents the accumulated drift of earlier steps
from entering the estimate again.
-/

noncomputable section
namespace Damping.Transfer.Modal.Guide

open Damping.Arcs Damping.Waits
open Kirchhoff.Unified.Stage (radius)
open Kirchhoff.Weights.Old (Period Readings)
open Finset Real

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}
variable {F : Trace ι} {X : Guide ι Q} {a R B L C J T m ε Y : ℝ}
variable {U S H : ℕ → ℝ} {p : ℕ → ℕ} {u n : ℕ}

theorem AtStep.aligned (h : X.AtStep F a R C J T m U S H p n u)
    (hf : F.Valid a R B L C T ε U S H p n) (hu : u < n)
    (hJ : 1+C^2*T ≤ J) :
    Aligned (F.active u) T (J * (X.deviation u + radius a R U S H p u))
      (relative a R (nodeGen S H p u) F.frequency)
      (decay a R F.base (nodeGen S H p u) F.frequency F.friction) (X.idealFreq u) 0
      (F.coefficient u) (stiffness (F.active u) (X.source u).val.1 (X.y u (X.source u)))
      (F.x u) (F.v u) (X.y u (X.source u)) (X.w u (X.source u)) := by
  have ha := hf.full hu
  have hT := ha.time
  have h₁ := (le_add_of_nonneg_right (mul_nonneg (sq_nonneg C) hT)).trans hJ
  have hj := zero_le_one.trans h₁
  have hd := h.nonneg
  have hr := ha.scale
  have hm : J * radius a R U S H p u ≤ J * (X.deviation u + radius a R U S H p u) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) hj
  refine ⟨by positivity, fun i hi => (h.rounded i hi).trans hm, ?_, ?_, ?_⟩
  · intro i hi
    rw [Pi.zero_apply, sub_zero, abs_of_nonneg (ha.damp i (hf.active u hu hi))]
    exact (hf.active_damping hu i hi).trans ((le_mul_of_one_le_left hr h₁).trans hm)
  · exact fun i hi => (h.initial i hi).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) hj)
  · intro t ht
    have hq : (X.source u).val.1 = stiffness (F.passive u) F.base (F.x u) 0 :=
      congrArg Prod.fst h.source
    unfold Trace.coefficient
    rw [hf.split hu] at ha ⊢
    have hb := ha.offset sdiff_disjoint (hf.slow hu) (X.source u).val.1 (X.y u (X.source u)) ht
    rw [hq, sub_self, abs_zero, zero_add] at hb
    rw [hq]
    exact hb.trans ((mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left zero_le_one).trans hJ) hr).trans hm)

theorem AtStep.track (h : X.AtStep F a R C J T m U S H p n u)
    (hf : F.Valid a R B L C T ε U S H p n) (hu : u < n)
    (hJ : 1+C^2*T ≤ J) (hY : alignmentPrice (Arcs.ceiling C) T m * J ≤ Y)
    (hy : 0 ≤ Y) :
    Period.Close (physical (F.coefficient u) (F.duration u)) (X.period F u (X.source u))
      (Y * (X.deviation u + radius a R U S H p u + F.sigma a R S H p u)) := by
  have ha := hf.full hu
  have hb := hf.box u hu
  have hac := ha.active (hf.active u hu) (hf.card u hu)
    (fun _ hi => (hb.active (hf.active u hu hi) hi).trans hb.bound)
  have hp := aligned_period (h.aligned hf hu hJ) hac (h.ideal.ideal_active (hf.card u hu))
    h.low h.actualHit h.idealHit
  refine hp.mono ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hY (add_nonneg h.nonneg ha.scale)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (moment_nonneg ..)) hy)

def chartPrice (C J T m : ℝ) := 6 * (J + stoppedError (Arcs.ceiling C) T m * J)

theorem chartPrice_nonneg (hc : 0 ≤ C) (hj : 0 ≤ J) (ht : 0 ≤ T) (hm : 0 < m) :
    0 ≤ chartPrice C J T m := by
  have := stoppedError_nonneg (hc.trans (ceiling_ge hc)) ht hm
  unfold chartPrice
  positivity

theorem AtStep.no_reset (h : X.AtStep F a R C J T m U S H p n u)
    (hf : F.Valid a R B L C T ε U S H p n) (hu : u+1 < n)
    (hJ : 1+C^2*T ≤ J) :
    (F.path a R U S H p).SectionRead (unit a R S H p) C (chartPrice C J T m)
      (X.error (radius a R U S H p) u) u (X.low u) := by
  have hu' := Nat.lt_of_succ_lt hu
  have ha := hf.full hu'
  have hb := hf.box u hu'
  have hv := ha.scale
  have hn := h.nonneg
  have hn' := h.next
  have hd := (dist_nonneg : 0 ≤ dist (X.source u) (X.arrive u))
  have hd' := (dist_nonneg : 0 ≤ dist (X.arrive u) (X.source (u+1)))
  refine ⟨?_, hf.slow hu', hf.target_phase hu, ?_, h.low, h.prescribed hu, h.actualHit.zero,
    h.orientation_sum hf hu, ?_⟩
  · change radius a R U S H p u ≤ _
    unfold error
    linarith only [hn,hn',hd,hd']
  · change ‖F.param u (u+1) - F.param u u‖ ≤ _
    rw [h.change hu, error]
    linarith only [hv,hn,hn',hd']
  · have hac := ha.active (hf.active u hu') (hf.card u hu')
      (fun _ hi => (hb.active (hf.active u hu' hi) hi).trans hb.bound)
    have h₁ := (le_add_of_nonneg_right (mul_nonneg (sq_nonneg C) ha.time)).trans hJ
    have hj := zero_le_one.trans h₁
    have hstop := stoppedError_nonneg ha.control.pos.le ha.time h.actualHit.margin
    have ht := aligned_target (h.aligned hf hu' hJ) hac (h.ideal.ideal_active (hf.card u hu'))
      h.low h.actualHit h.idealHit (add_nonneg hn' (mul_nonneg hj hd)) (h.previous hu)
    refine ht.trans ?_
    have htar : X.targetError u + J * dist (X.source u) (X.arrive u) ≤
        J * X.error (radius a R U S H p) u := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (show X.targetError u + dist (X.source u) (X.arrive u) ≤
          X.error (radius a R U S H p) u by unfold error; linarith only [hn,hv,hd']) hj)
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hn' h₁) le_rfl
    have herr : X.deviation u + radius a R U S H p u ≤ X.error (radius a R U S H p) u :=
      (le_add_of_nonneg_right (add_nonneg hd hd')).trans (le_add_of_nonneg_right hn')
    exact (mul_le_mul_of_nonneg_left (add_le_add htar
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr hj) hstop))
      (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by unfold chartPrice; ring)

end Damping.Transfer.Modal.Guide
