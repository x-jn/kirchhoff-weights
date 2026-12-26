module

public import Kirchhoff.Cascade.CutReturns
public import Kirchhoff.Cascade.CutDecay
public import Kirchhoff.Cascade.Wiring
public import Kirchhoff.Cascade.BandPhysical
public import Kirchhoff.Cascade.ProfileFlight

@[expose] public section

/-!
# Chronological sampling of a cut orbit

Integer time zero is the last source cut and integer time one is the first
target cut. The difference of two successive physical times is the duration
of the corresponding section branch, including the central transition.
-/

noncomputable section

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark BoundedContinuousFunction
open BandTransport (clockAt cutAt)
open Trial (Node Step edge index)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}
    {p : Base ι} {x : ℤ →ᵇ Coords r} {n : ℤ}

/-- Physical time of an integer point on the two-sided connection. -/
def clock (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) : ℝ :=
  if n ≤ 0 then b.leftTimes p x (-n).toNat else b.rightTimes p x (n-1).toNat

theorem clock_left (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) (j : ℕ) :
    b.clock p x (-(j:ℤ)) = b.leftTimes p x j := by
  rw [clock, ite_eq_left (by omega), neg_neg, Int.toNat_natCast]

theorem clock_right (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) (j : ℕ) :
    b.clock p x ((j:ℤ)+1) = b.rightTimes p x j := by
  rw [clock, ite_eq_right (by omega), add_sub_cancel_right, Int.toNat_natCast]

@[simp] theorem clock_zero (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) :
    b.clock p x 0 = 0 := by simp [clock, leftTimes, Branch.backwardTimes]

@[simp] theorem clock_one (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) :
    b.clock p x 1 = b.fly.time (p,x 0) := by simp [clock, rightTimes, Branch.forwardTimes]

theorem clock_succ (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) :
    b.clock p x (n+1) = b.clock p x n + b.time (tag n) (p,x n) := by
  rcases lt_trichotomy n 0 with h | h | h
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = -((j+1:ℕ):ℤ) := ⟨(-n-1).toNat,by omega⟩
    rw [tag_left h, show -((j+1:ℕ):ℤ)+1 = -(j:ℤ) by omega, clock_left, clock_left,
      leftTimes, Branch.backwardTimes_step]
    exact (sub_add_cancel _ (b.left.time (p,pastCoords x (j+1)))).symm
  · subst n
    rw [zero_add, clock_zero, clock_one, zero_add]
    rfl
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = (j:ℤ)+1 := ⟨(n-1).toNat,by omega⟩
    rw [tag_right h, show (j:ℤ)+1+1 = ((j+1:ℕ):ℤ)+1 by omega, clock_right, clock_right,
      rightTimes, Branch.forwardTimes_step]
    rfl


theorem Orbit.clock_strictMono (h : b.Orbit p x) : StrictMono (b.clock p x) := by
  refine strictMono_int_of_lt_succ fun j => ?_
  rw [clock_succ]
  exact lt_add_of_pos_right _ (h.mem j).2

/-- Physical phase in the original ambient ordering. -/
def sample (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) :=
  flow p.1.1 p.2 (start (p,x 0)) (b.clock p x n)

theorem Orbit.sample_left (h : b.Orbit p x) (hn : n ≤ 0) :
    b.sample p x n = start (p,x n) := by
  rw [sample, clock, ite_eq_left hn, h.left_flow, pastCoords,
    show -((-n).toNat:ℤ) = n by omega]

theorem Orbit.sample_right (h : b.Orbit p x) (hn : 0 < n) :
    b.sample p x n = start (p,b.frame.symm (x n)) := by
  rw [sample, clock, ite_eq_right hn.not_ge, h.right_flow, futureCoords,
    show ((n-1).toNat:ℤ)+1 = n by omega]

theorem Orbit.section_left (h : b.Orbit p x) (hn : n ≤ 0) :
    b.sample p x n ∈ Mark.sectionSet p.1.1 p.1.2 r := by
  rw [h.sample_left hn]
  apply lift_mem_section
  rcases hn.eq_or_lt with hn | hn
  · subst n
    exact b.fly.valid h.central_mem.1
  · have hm := h.mem n
    rw [tag_left hn] at hm
    exact b.left.valid hm.1

theorem Orbit.section_right (h : b.Orbit p x) (hn : 0 < n) :
    b.sample p x n ∈ Mark.sectionSet p.1.1 p.1.2 k := by
  rw [h.sample_right hn]
  apply lift_mem_section
  have hm := h.mem n
  rw [tag_right hn] at hm
  exact b.right.valid hm.1

theorem sample_succ (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) :
    b.sample p x (n+1) =
      flow p.1.1 p.2 (b.sample p x n) (b.time (tag n) (p,x n)) := by
  rw [sample, clock_succ, flow_add]
  rfl


variable {N : ℕ} {w : ℕ → ℕ} {s t : Node N w} {E : ℕ → PassiveRoute.Piece}

/-- The trial time index is exactly the index of the section hit. -/
theorem clockAt_eq (hl : (E (edge s)).L = b.leftTimes p x)
    (hr : (E (edge s)).R = b.rightTimes p x) :
    clockAt E s = b.clock p x (Wiring.time s).val := by
  rw [clockAt, cutAt, Wiring.index_time, clock]
  by_cases hn : index s ≤ w (edge s)
  · rw [ite_eq_left hn, ite_eq_left (by omega), hl,
      show (-((index s : ℤ) - w (edge s))).toNat = w (edge s) - index s by omega]
  · rw [ite_eq_right hn, ite_eq_right (by omega), hr,
      show ((index s : ℤ) - w (edge s) - 1).toNat = index s - (w (edge s)+1) by omega]

theorem clockAt_step (hs : Step s t)
    (hl : (E (edge s)).L = b.leftTimes p x)
    (hr : (E (edge s)).R = b.rightTimes p x) :
    clockAt E t = clockAt E s +
      b.time (tag (Wiring.time s).val) (p,x (Wiring.time s).val) := by
  have hl' : (E (edge t)).L = b.leftTimes p x := by rwa [← hs.1]
  have hr' : (E (edge t)).R = b.rightTimes p x := by rwa [← hs.1]
  rw [clockAt_eq hl' hr', clockAt_eq hl hr, Wiring.step_time hs, clock_succ]

theorem Orbit.clockAt_lt (h : b.Orbit p x) (hs : Step s t)
    (hl : (E (edge s)).L = b.leftTimes p x)
    (hr : (E (edge s)).R = b.rightTimes p x) :
    clockAt E s < clockAt E t := by
  rw [clockAt_step hs hl hr]
  exact lt_add_of_pos_right _ (h.mem _).2


theorem Orbit.slot_left (h : b.Orbit p x) (hn : n ≤ 0) (j : {j : ι // j ≠ r}) :
    Gluing.slot (b.sample p x n) j.val = x n j := by
  rw [h.sample_left hn]
  exact congrFun (read_lift p.1.1 p.1.2 r (x n)) j

theorem Orbit.slot_right (h : b.Orbit p x) (hn : 0 < n) (j : {j : ι // j ≠ k}) :
    Gluing.slot (b.sample p x n) j.val = b.frame.symm (x n) j := by
  rw [h.sample_right hn]
  exact congrFun (read_lift p.1.1 p.1.2 k (b.frame.symm (x n))) j

/-- The cut profile is read from the same physical trajectory throughout
each individual step. -/
theorem sample_profile (hc : (E (edge s)).c =
      Factors.profile p.1.1 p.2 (start (p,x 0)))
    (hl : (E (edge s)).L = b.leftTimes p x) (hr : (E (edge s)).R = b.rightTimes p x)
    (u : ℝ) : (E (edge s)).c (clockAt E s + u) =
      Modal.coeff p.1.1 (flow p.1.1 p.2 (b.sample p x (Wiring.time s).val) u) := by
  rw [hc, Factors.profile, clockAt_eq hl hr, sample, flow_add]

variable {D : Trial.Data N w Gluing.Pair}


/-- Comparison with the restored trial reference, in any enumerating
equivalence of the active coordinates. -/
theorem sample_reference {o : ι} {η : ↥(Trial.activeModes s) → ℝ}
    {e : ι ≃ ↥(Trial.activeModes s)}
    (hc : (E (edge s)).c = Factors.profile p.1.1 p.2 (start (p,x 0)))
    (hl : (E (edge s)).L = b.leftTimes p x) (hr : (E (edge s)).R = b.rightTimes p x)
    (he : e o = Trial.activeMark s) (hh : ∀ j, η (e j) = p.2 j)
    (hz : b.sample p x (Wiring.time s).val ∈ Mark.sectionSet p.1.1 p.1.2 o)
    (hslot : ∀ j, j ≠ o →
      Gluing.slot (b.sample p x (Wiring.time s).val) j = D.ref s (e j).val)
    (u : ℝ) : (E (edge s)).c (clockAt E s + u) =
      Modal.coeff p.1.1 (TrialArc.ideal p.1.1 p.1.2 D.ref s η u) :=
  (sample_profile hc hl hr u).trans (BandTransport.reference_coeff he hz hslot hh u).symm


open Trial (profileSlot profileEquiv profileEquiv_kept profileEquiv_omitted slotCount)
open Trial.ProfileFlight (Axis profileSlot_natural)

variable {η : ↥(Trial.activeModes s) → ℝ}

theorem Orbit.reference_left (h : b.Orbit p x) (hn : (Wiring.time s).val ≤ 0)
    (I : Axis r) (hi : Fintype.card (Axis r) = slotCount (edge s))
    (hc : (E (edge s)).c = Factors.profile p.1.1 p.2 (start (p,x 0)))
    (hl : (E (edge s)).L = b.leftTimes p x) (hr : (E (edge s)).R = b.rightTimes p x)
    (hh : ∀ j, η (profileEquiv s r I hi j) = p.2 j)
    (hd : ∀ j, D.ref s (profileSlot s I hi j) = x (Wiring.time s).val j)
    (u : ℝ) : (E (edge s)).c (clockAt E s + u) =
      Modal.coeff p.1.1 (TrialArc.ideal p.1.1 p.1.2 D.ref s η u) := by
  refine sample_reference hc hl hr (profileEquiv_omitted s r I hi) hh
    (h.section_left hn) ?_ u
  intro j hj
  have he := profileEquiv_kept s r I hi ⟨j,hj⟩
  exact (h.slot_left hn ⟨j,hj⟩).trans ((hd ⟨j,hj⟩).symm.trans (congrArg (D.ref s) he.symm))

theorem Orbit.reference_right (h : b.Orbit p x) (hn : 0 < (Wiring.time s).val)
    (I : Axis r) (hi : Fintype.card (Axis r) = slotCount (edge s))
    (J : Axis k) (hj : Fintype.card (Axis k) = slotCount (edge s))
    (d : Axis r ≃ Axis k) (hdI : d I = J)
    (hf : ∀ v j, b.frame.symm v j = v (d.symm j))
    (hc : (E (edge s)).c = Factors.profile p.1.1 p.2 (start (p,x 0)))
    (hl : (E (edge s)).L = b.leftTimes p x) (hr : (E (edge s)).R = b.rightTimes p x)
    (hh : ∀ j, η (profileEquiv s k J hj j) = p.2 j)
    (hd : ∀ j, D.ref s (profileSlot s I hi j) = x (Wiring.time s).val j)
    (u : ℝ) : (E (edge s)).c (clockAt E s + u) =
      Modal.coeff p.1.1 (TrialArc.ideal p.1.1 p.1.2 D.ref s η u) := by
  refine sample_reference hc hl hr (profileEquiv_omitted s k J hj) hh
    (h.section_right hn) ?_ u
  intro j hj'
  let l : Axis k := ⟨j,hj'⟩
  have he := profileSlot_natural d s I hi hj (d.symm l)
  rw [d.apply_symm_apply, hdI] at he
  have hu := h.slot_right hn l
  rw [hf, ← hd, ← he, ← profileEquiv_kept] at hu
  exact hu

end Kirchhoff.Cascade.Cut
