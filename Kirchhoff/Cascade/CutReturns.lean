module

public import Kirchhoff.Cascade.Cut
public import Kirchhoff.Cascade.SectionTail

@[expose] public section

/-!
# Physical returns of a cut connection

The left and right half-orbits of a cut use different section charts.
The central flight changes between them without changing the physical
trajectory. The cut times below are counted outwards from that flight,
with time zero at its source. Every resulting mark has positive velocity.
-/

noncomputable section

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark Filter BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}

/-- Coordinates at the source cut and at successive earlier returns. -/
def pastCoords (x : ℤ →ᵇ Coords r) (n : ℕ) : Coords r := x (-(n:ℤ))

variable (b : Cut r k)

/-- The frame is undone before applying the receiving chart. -/
def futureCoords (x : ℤ →ᵇ Coords r) (n : ℕ) : Coords k := b.frame.symm (x ((n:ℤ)+1))

def leftTimes (p : Base ι) (x : ℤ →ᵇ Coords r) : ℕ → ℝ :=
  b.left.backwardTimes p (pastCoords x) 0

def rightTimes (p : Base ι) (x : ℤ →ᵇ Coords r) : ℕ → ℝ :=
  b.right.forwardTimes p (b.futureCoords x) (b.fly.time (p,x 0))

variable {b} {p : Base ι} {x : ℤ →ᵇ Coords r} {l u : Coords r}

private theorem past_tag (n : ℕ) : tag (-((n+1:ℕ):ℤ)) = 0 := by
  unfold tag
  rw [ite_eq_left (by omega : -((n+1:ℕ):ℤ) < 0)]

private theorem future_tag (n : ℕ) : tag ((n:ℤ)+1) = 2 := by
  unfold tag
  rw [ite_eq_right (by omega : ¬(n:ℤ)+1 < 0), ite_eq_right (by omega : ¬(n:ℤ)+1 = 0)]

namespace Orbit

variable (h : b.Orbit p x)
include h


theorem past_mem (n : ℕ) :
    (p,pastCoords x (n+1)) ∈ b.left.source ∧ 0 < b.left.time (p,pastCoords x (n+1)) := by
  have hm := h.mem (-((n+1:ℕ):ℤ))
  rw [past_tag] at hm
  exact hm

theorem central_mem :
    (p,x 0) ∈ b.fly.source ∧ 0 < b.fly.time (p,x 0) :=
  h.mem 0

theorem future_mem (n : ℕ) :
    (p,b.futureCoords x n) ∈ b.right.source ∧ 0 < b.right.time (p,b.futureCoords x n) := by
  have hm := h.mem ((n:ℤ)+1)
  rw [future_tag] at hm
  exact hm

theorem past_step (n : ℕ) : b.left.flight p (pastCoords x (n+1)) = pastCoords x n := by
  have hs := h.step (-((n+1:ℕ):ℤ))
  rw [past_tag, show -((n+1:ℕ):ℤ) + 1 = -(n:ℤ) by omega] at hs
  exact hs.symm

theorem central_step : b.fly.flight p (x 0) = b.futureCoords x 0 := by
  have hs : x 1 = b.frame (b.fly.flight p (x 0)) := h.step 0
  simp only [futureCoords, Nat.cast_zero, zero_add, hs, b.frame.symm_apply_apply]

theorem future_step (n : ℕ) : b.right.flight p (b.futureCoords x n) = b.futureCoords x (n+1) := by
  have hs := h.step ((n:ℤ)+1)
  rw [future_tag] at hs
  change x ((n:ℤ)+1+1) = b.frame (b.right.flight p (b.futureCoords x n)) at hs
  rw [show (n:ℤ)+1+1 = ((n+1:ℕ):ℤ)+1 by omega] at hs
  simpa only [b.frame.symm_apply_apply] using! (congrArg b.frame.symm hs).symm


/-- End of the middle flight in the original physical variables. -/
theorem central_flow :
    flow p.1.1 p.2 (start (p,x 0)) (b.fly.time (p,x 0)) = start (p,b.futureCoords x 0) := by
  have hs : b.fly.advance (p,x 0) = (p,b.futureCoords x 0) := Prod.ext rfl h.central_step
  rw [← hs, b.fly.start_advance h.central_mem.1]
  rfl

theorem left_flow (n : ℕ) :
    flow p.1.1 p.2 (start (p,x 0)) (b.leftTimes p x n) = start (p,pastCoords x n) :=
  b.left.backwardTimes_flow p 0 (by simp [pastCoords]) (fun j => (h.past_mem j).1)
    h.past_step n

theorem right_flow (n : ℕ) :
    flow p.1.1 p.2 (start (p,x 0)) (b.rightTimes p x n) = start (p,b.futureCoords x n) :=
  b.right.forwardTimes_flow p _ h.central_flow (fun j => (h.future_mem j).1) h.future_step n

theorem times_ordered :
    StrictAnti (b.leftTimes p x) ∧ 0 < b.rightTimes p x 0 ∧ StrictMono (b.rightTimes p x) := by
  refine ⟨b.left.backwardTimes_strictAnti p 0 (fun n => (h.past_mem n).2), ?_,
    b.right.forwardTimes_strictMono p _ (fun n => (h.future_mem n).2)⟩
  simpa only [rightTimes, Branch.forwardTimes, Finset.range_zero, Finset.sum_empty,
    add_zero] using! h.central_mem.2


/-- All left cuts are positive crossings in the source chart and all
right cuts are positive crossings in the target chart. -/
theorem oriented :
    (∀ n, 0 < (flow p.1.1 p.2 (start (p,x 0)) (b.leftTimes p x n)).2 r) ∧
    (∀ n, 0 < (flow p.1.1 p.2 (start (p,x 0)) (b.rightTimes p x n)).2 k) := by
  constructor
  · intro n
    rw [h.left_flow]
    have hm : (p,pastCoords x n) ∈ admissible r := by
      cases n with
      | zero => simpa only [pastCoords, Nat.cast_zero, neg_zero] using b.fly.valid h.central_mem.1
      | succ n => exact b.left.valid (h.past_mem n).1
    exact (lift_mem_section (show pastCoords x n ∈ Mark.domain p.1.1 p.1.2 r from hm)).2.1
  · intro n
    rw [h.right_flow]
    have hm := b.right.valid (h.future_mem n).1
    exact (lift_mem_section (show b.futureCoords x n ∈ Mark.domain p.1.1 p.1.2 k from hm)).2.1

variable {C D μ : ℝ}

theorem past_returns (hL : b.Fixed 0 p l) (hμ : 0 < μ)
    (hl : ∀ n : ℕ, ‖x (-(n:ℤ)) - l‖ ≤ C * Real.exp (-μ * n)) :
    ModalTail.Returns p.1.1 p.2 (start (p,x 0)) (start (p,l)) (b.leftTimes p x)
      (-b.time 0 (p,l)) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hl 0)
  have he : ∀ᶠ n in atTop, ‖pastCoords x n - l‖ ≤ C * Real.exp (-μ)^n :=
    Eventually.of_forall fun n => by
      rw [← Real.exp_natCast_mul, mul_comm (n:ℝ)]
      exact hl n
  exact b.left.backwardTimes_returns 0 (p := (p,l)) hL.mem.1 hL.eq.symm hC
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ)) he
    (by simp [pastCoords]) (fun n => (h.past_mem n).1) h.past_step

theorem future_returns (hR : b.Fixed 2 p u) (hμ : 0 < μ)
    (hu : ∀ n : ℕ, ‖x ((n:ℤ)+1) - u‖ ≤ D * Real.exp (-μ * n)) :
    ModalTail.Returns p.1.1 p.2 (start (p,x 0)) (start (b.target (p,u))) (b.rightTimes p x)
      (b.time 2 (p,u)) := by
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hu 0)
  let K := ‖b.frame.symm.toContinuousLinearMap‖
  have hK : 0 ≤ K := norm_nonneg _
  have he : ∀ᶠ n in atTop, ‖b.futureCoords x n - b.frame.symm u‖ ≤
      K * D * Real.exp (-μ)^n := by
    refine Eventually.of_forall fun n => ?_
    rw [futureCoords, ← map_sub, ← Real.exp_natCast_mul, mul_comm (n:ℝ), mul_assoc]
    exact (b.frame.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hu n) hK)
  exact b.right.forwardTimes_returns _ (p := b.target (p,u)) hR.mem.1 (mul_nonneg hK hD)
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ)) he h.central_flow
    (fun n => (h.future_mem n).1) h.future_step


/-- Both physical tails use the same initial condition. Their estimates
may have different prefactors even when the exponents coincide. -/
theorem returns (hL : b.Fixed 0 p l) (hR : b.Fixed 2 p u) (hμ : 0 < μ)
    (hl : ∀ n : ℕ, ‖x (-(n:ℤ)) - l‖ ≤ C * Real.exp (-μ * n))
    (hu : ∀ n : ℕ, ‖x ((n:ℤ)+1) - u‖ ≤ D * Real.exp (-μ * n)) :
    ModalTail.Returns p.1.1 p.2 (start (p,x 0)) (start (p,l)) (b.leftTimes p x)
        (-b.time 0 (p,l)) ∧
    ModalTail.Returns p.1.1 p.2 (start (p,x 0)) (start (b.target (p,u))) (b.rightTimes p x)
        (b.time 2 (p,u)) :=
  ⟨h.past_returns hL hμ hl, h.future_returns hR hμ hu⟩

end Orbit

theorem Fixed.periodic_left (hL : b.Fixed 0 p l) :
    Function.Periodic (flow p.1.1 p.2 (start (p,l))) (b.time 0 (p,l)) :=
  periodic_of_return (b.left.periodic_start (p := (p,l)) hL.mem.1 hL.eq.symm)

theorem Fixed.periodic_right (hR : b.Fixed 2 p u) :
    Function.Periodic (flow p.1.1 p.2 (start (b.target (p,u)))) (b.time 2 (p,u)) := by
  have hs : u = b.frame (b.right.map (b.target (p,u))) := hR.eq
  have he : b.right.map (b.target (p,u)) = (b.target (p,u)).2 := by
    simpa only [b.frame.symm_apply_apply] using! (congrArg b.frame.symm hs).symm
  exact periodic_of_return (b.right.periodic_start hR.mem.1 he)

end Kirchhoff.Cascade.Cut
