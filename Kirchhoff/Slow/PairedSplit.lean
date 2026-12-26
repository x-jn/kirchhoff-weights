module

public import Kirchhoff.Slow.EndpointSplit
public import Kirchhoff.Slow.PairedMatching

@[expose] public section

/-!
# Hyperbolic returns at the four vertices

The first return length is measured in elementary section hits. Positive
multiples are allowed, in particular the doubled return which removes
all the restoring signs. The derivative is in the unframed four-dimensional
section, at the same points as in the planar links.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Cascade Estimate Endpoint WordSolvers
open Certificate.Symbolic

set_option maxRecDepth 4096

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (j : Letter)

theorem issuer_split_mul {n : ℕ} (hn : 0 < n) :
    Split (product (physicalJac (D.solution j) .issuer) (n * pastHits j)) := by
  have hp := D.issuer_shadow j
  refine (physical_split (D.solution j) .issuer false (Nat.mul_pos hn hp.pos) ?_ ?_
    ((D.cutoff j).issuer_on_axis (D.solution j)) (D.regular j .issuer)).1
  · rw [Nat.cast_mul]
    exact hp.code.nat_mul n
  · rw [Nat.cast_mul]
    exact (D.issuer_periodic j).nat_mul n

theorem receiver_split_mul {n : ℕ} (hn : 0 < n) :
    Split (product (physicalJac (D.solution j) .receiver) (n * futureHits w ε j)) := by
  have hp := D.receiver_shadow j
  refine (physical_split (D.solution j) .receiver true (Nat.mul_pos hn hp.pos) ?_ ?_
    ((D.cutoff j).receiver_on_axis (D.solution j)) (D.regular j .receiver)).1
  · change Function.Periodic (nodes w ε j .receiver) _
    rw [Nat.cast_mul,last_code]
    exact hp.code.nat_mul n
  · rw [Nat.cast_mul]
    exact (D.receiver_periodic j).nat_mul n

theorem issuer_split_single :
    Split (product (physicalJac (D.solution j) .issuer) (pastHits j)) := by
  simpa only [one_mul] using D.issuer_split_mul j (show 0 < 1 by decide)

theorem receiver_split_single :
    Split (product (physicalJac (D.solution j) .receiver) (futureHits w ε j)) := by
  simpa only [one_mul] using D.receiver_split_mul j (show 0 < 1 by decide)

theorem issuer_split :
    Split (product (physicalJac (D.solution j) .issuer) (2 * pastHits j)) :=
  D.issuer_split_mul j (by decide)

theorem receiver_split :
    Split (product (physicalJac (D.solution j) .receiver) (2 * futureHits w ε j)) :=
  D.receiver_split_mul j (by decide)

end Kirchhoff.Slow.Chain.Pattern.Paired
