module

public import Kirchhoff.Slow.PairedMatching
public import Kirchhoff.Dynamics.PhysicalTracking
public import Kirchhoff.Dynamics.SignedGerms
public import Kirchhoff.Slow.TripleAxis

@[expose] public section

/-!
# Sampling at sign-restoring periods

The connecting word starts its right tail at a nonzero hit index. Its
cumulative reflection there gives the exact outgoing signs. Sampling a
full period on either side then leaves the chart unchanged. Both copies
of the replaced pair are assigned the same initial sign. This determines
all signed choices over the whole repeated itinerary.
-/

noncomputable section

namespace Kirchhoff.Slow.TripleFlight

open Itinerary PhysicalLift

theorem orientation_period (σ : Order) (s : Section.Side)
    {l : ℤ → Node} {m : ℤ} (hp : Function.Periodic l m) :
    Function.Periodic (orientation σ s l) (2 * m) := by
  have he : (fun i => l (m+i)) = l := funext fun i => by rw [add_comm, hp]
  have ht (n : ℤ) :
      orientation σ s l (m+n) = orientation σ s l m * orientation σ s l n := by
    rw [orientation_translate, he]
  intro n
  rw [show n + 2*m = m + (m+n) by ring, ht, ht, ← mul_assoc]
  have hsq : orientation σ s l m * orientation σ s l m = 1 := funext fun i => by
    rw [Pi.mul_apply, ← sq, orientation_sq, Pi.one_apply]
  rw [hsq, one_mul]

end Kirchhoff.Slow.TripleFlight

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Cascade Certificate PhysicalLift TripleFlight

variable {w : Symbolic.AllRows} {ε : ℝ} (D : Paired w ε) (j : Letter)


def incoming (_w : Symbolic.AllRows) (_ε : ℝ) (j : Letter) (k : ℤ) : ℤ :=
  k * (2 * (pastHits j : ℤ))

def outgoing (w : Symbolic.AllRows) (ε : ℝ) (j : Letter) (k : ℤ) : ℤ :=
  firstRight w ε j + k * (2 * (futureHits w ε j : ℤ))

/-- Reflection accumulated during the finite transition. -/
def parity (w : Symbolic.AllRows) (ε : ℝ) (j : Letter) : Fin 2 → ℝ :=
  BilateralFlight.orientation (nodes w ε j .connecting) (firstRight w ε j)

theorem parity_sq (w : Symbolic.AllRows) (ε : ℝ) (j : Letter) (i : Fin 2) :
    parity w ε j i ^ 2 = 1 :=
  BilateralFlight.orientation_sq _ _ _

include D in
theorem incoming_orientation (σ : Order) {k : ℤ} (hk : k ≤ 0) :
    orientation σ (ArcWord.side j) (nodes w ε j .connecting) (incoming w ε j k) = 1 := by
  have hp : Function.Periodic (nodes w ε j .issuer) (pastHits j : ℤ) :=
    (D.issuer_shadow j).code
  let n := k * (2 * (pastHits j : ℤ))
  have hn : n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (by positivity)
  have he : BilateralFlight.orientation (nodes w ε j .connecting) n =
      BilateralFlight.orientation (nodes w ε j .issuer) n := by
    by_cases hn' : n = 0
    · simp [hn']
    have hag : FlightTails.Agrees false (nodes w ε j .connecting) (nodes w ε j .issuer) :=
      fun _ h => issuer_labels j h
    simpa only [show FlightTails.slot false (-n-1).toNat = n from by
      simp [FlightTails.slot]; omega] using FlightTails.same_orientation hag (-n-1).toNat
  change orientation σ (ArcWord.side j) _ n = _
  rw [show orientation σ (ArcWord.side j) (nodes w ε j .connecting) n =
    orientation σ (ArcWord.side j) (nodes w ε j .issuer) n from congrArg (· ∘ _) he]
  exact ((orientation_period σ _ hp).int_mul_eq k).trans (orientation_zero _ _ _)


include D in
theorem outgoing_orientation (σ : Order) {k : ℤ} (hk : 0 ≤ k) :
    orientation σ (ArcWord.side j) (nodes w ε j .connecting) (outgoing w ε j k) =
      parity w ε j ∘ source σ (ArcWord.side j) := by
  have hp : Function.Periodic (nodes w ε j .receiver) (futureHits w ε j : ℤ) := by
    rw [last_code]
    exact (D.receiver_shadow j).code
  let n := k * (2 * (futureHits w ε j : ℤ))
  have hn : 0 ≤ n := by unfold n; positivity
  have hag : FlightTails.Agrees true
      (fun i => nodes w ε j .connecting (firstRight w ε j + i)) (nodes w ε j .receiver) :=
    fun _ h => receiver_labels j h
  have ht := orientation_agrees σ (ArcWord.side j) hag n.toNat
  have hs : FlightTails.slot true n.toNat = n := by
    simp only [FlightTails.slot, ite_true, Int.toNat_of_nonneg hn]
  rw [hs, show orientation σ (ArcWord.side j) (nodes w ε j .receiver) n = 1 from
    ((orientation_period σ _ hp).int_mul_eq k).trans (orientation_zero _ _ _), mul_one] at ht
  exact ht


abbrev ordering (j : Letter) := order (ArcWord.side j) false

/-- Duplicate the sign of the mode being replaced. -/
def liftSign (j : Letter) (e : Fin 2 → ℝ) : Fin 3 → ℝ :=
  e ∘ source (ordering j) (ArcWord.side j)

theorem liftSign_sq {e : Fin 2 → ℝ} (he : ∀ i, e i ^ 2 = 1) (k : Fin 3) :
    liftSign j e k ^ 2 = 1 := he _

theorem liftSign_support (j : Letter) (e : Fin 2 → ℝ) (right : Bool) :
    liftSign j e ∘ support (ordering j) (ArcWord.side j) right = e := by
  funext k
  simp [liftSign, source_support]

def nextSign (w : Symbolic.AllRows) (ε : ℝ) (j : Letter) (e : Fin 2 → ℝ) : Fin 2 → ℝ :=
  e * parity w ε j

theorem nextSign_sq {e : Fin 2 → ℝ} (he : ∀ i, e i ^ 2 = 1) (k : Fin 2) :
    nextSign w ε j e k ^ 2 = 1 := by
  rw [nextSign, Pi.mul_apply, mul_pow, he, parity_sq, one_mul]


/-- Signed charts for the three matched sequences. -/
abbrev signed (w : Symbolic.AllRows) (ε : ℝ) (j : Letter) (r : Estimate.Route)
    (e : Fin 2 → ℝ) :=
  SignedGerms.signedChart (ordering j) (ArcWord.side j) ε (nodes w ε j r) (liftSign j e)

theorem signed_zero (w : Symbolic.AllRows) (ε : ℝ) (j : Letter) (r : Estimate.Route)
    (e : Fin 2 → ℝ) (z : RawOrbit.Space) :
    signed w ε j r e 0 z =
      Modal.reflectPairs (liftSign j e) (initial (ordering j) (ArcWord.side j) ε z) := by
  rw [signed, SignedGerms.signedChart_eq, orientation_zero, mul_one]
  rfl

include D in
theorem incoming_signed (e : Fin 2 → ℝ) {k : ℤ} (hk : k ≤ 0) :
    signed w ε j .connecting e (incoming w ε j k) = signed w ε j .issuer e 0 := by
  rw [signed, signed, SignedGerms.signedChart_eq, SignedGerms.signedChart_eq,
    D.incoming_orientation j _ hk, orientation_zero]

include D in
theorem outgoing_signed (e : Fin 2 → ℝ) {k : ℤ} (hk : 0 ≤ k) :
    signed w ε j .connecting e (outgoing w ε j k) =
      signed w ε j .receiver (nextSign w ε j e) 0 := by
  rw [signed, signed, SignedGerms.signedChart_eq, SignedGerms.signedChart_eq,
    D.outgoing_orientation j _ hk, orientation_zero, mul_one]
  rfl


/-- Both ends of either planar edge share their physical orientation. -/
def stageSign (w : Symbolic.AllRows) (ε : ℝ) (r : Fin 4) : Fin 2 → ℝ :=
  if r = 0 then 1 else if r = 3 then parity w ε .F * parity w ε .G else parity w ε .F

theorem stageSign_sq (w : Symbolic.AllRows) (ε : ℝ) (r : Fin 4) (i : Fin 2) :
    stageSign w ε r i ^ 2 = 1 := by
  unfold stageSign
  split_ifs <;> simp [mul_pow, parity_sq]

/-- After a possible extra half-period of the one-hit word, only the
second sign is still needed at the final positive-velocity mark. -/
def finalReflection (w : Symbolic.AllRows) (ε : ℝ) : Fin 2 → ℝ :=
  ![1,stageSign w ε 3 0 * stageSign w ε 3 1]

theorem finalReflection_sq (w : Symbolic.AllRows) (ε : ℝ) (i : Fin 2) :
    finalReflection w ε i ^ 2 = 1 := by
  fin_cases i <;> simp [finalReflection, mul_pow, stageSign_sq]


theorem finalReflection_low (w : Symbolic.AllRows) (ε : ℝ) :
    finalReflection w ε 0 = 1 := rfl

theorem stageSign_F (w : Symbolic.AllRows) (ε : ℝ) :
    nextSign w ε .F (stageSign w ε 0) = stageSign w ε 1 :=
  one_mul _

theorem stageSign_G (w : Symbolic.AllRows) (ε : ℝ) :
    nextSign w ε .G (stageSign w ε 2) = stageSign w ε 3 := rfl

end Kirchhoff.Slow.Chain.Pattern.Paired
