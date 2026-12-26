module

public import Kirchhoff.Cascade.CutSampling
public import Kirchhoff.Cascade.SignedCut

@[expose] public section

/-!
# Invariance of the sampled profile under signs

The signs in the target chart are conjugated by the cut frame. The
physical crossing times and the entire scalar coefficient are unchanged.
-/

noncomputable section

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {e : ι → ℝ}
    (b : Cut r k) (he : ∀ j, e j ^ 2 = 1) (hr : e r = 1) (hk : e k = 1)
    (hf : ∀ z, ‖b.frame z‖ = ‖z‖)

theorem signed_time_path (p : Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) :
    (b.signed he hr hk).time (tag n) (p,b.signedPath he hf x n) =
      b.time (tag n) (p,x n) := by
  have h := b.signed_time he hr hk (tag n) (p,x n)
  rw [before_tag] at h
  exact h

theorem signed_clock (p : Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) :
    (b.signed he hr hk).clock p (b.signedPath he hf x) n = b.clock p x n := by
  induction n using Int.inductionOn' (b := 0) with
  | zero => rw [clock_zero, clock_zero]
  | succ n _ ih => rw [clock_succ, clock_succ, ih, signed_time_path]
  | pred n _ ih =>
    have h := (b.signed he hr hk).clock_succ p (b.signedPath he hf x) (n-1)
    rw [signed_time_path, sub_add_cancel, ih] at h
    have h' := b.clock_succ p x (n-1)
    rw [sub_add_cancel] at h'
    exact add_right_cancel (h.symm.trans h')

theorem signed_leftTimes (p : Base ι) (x : ℤ →ᵇ Coords r) :
    (b.signed he hr hk).leftTimes p (b.signedPath he hf x) = b.leftTimes p x := by
  funext j
  rw [← clock_left, ← clock_left, signed_clock]

theorem signed_rightTimes (p : Base ι) (x : ℤ →ᵇ Coords r) :
    (b.signed he hr hk).rightTimes p (b.signedPath he hf x) = b.rightTimes p x := by
  funext j
  rw [← clock_right, ← clock_right, signed_clock]


variable {b} {p : Base ι} {x : ℤ →ᵇ Coords r}

include hr in
theorem Orbit.signed_initial (h : b.Orbit p x) :
    start (p,b.signedPath he hf x 0) = reflectPairs e (start (p,x 0)) :=
  start_signedParams (b.fly.valid h.central_mem.1) he hr

include hr in
theorem Orbit.signed_profile (h : b.Orbit p x) :
    Factors.profile p.1.1 p.2 (start (p,b.signedPath he hf x 0)) =
      Factors.profile p.1.1 p.2 (start (p,x 0)) := by
  funext u
  rw [Factors.profile, Factors.profile, h.signed_initial he hr hf, flow_reflect he,
    coeff_reflect he]

end Kirchhoff.Cascade.Cut
