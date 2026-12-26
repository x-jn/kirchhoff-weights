module

public import Weights.DomainProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite radial telescope

A radial derivative introduces the next Laplacian with an extra factor of
the radius. These correction terms cancel all but the last derivative.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Radial

open Filter
open scoped Topology ContDiff

def coefficient : ℕ → ℝ
  | 0 => 1
  | n+1 => coefficient n / (4 * ((n : ℝ) + 1))

def telescope (a : ℕ → ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), coefficient j * r ^ (2*j) * a j r

theorem telescope_succ (a : ℕ → ℝ → ℝ) (n : ℕ) (r : ℝ) :
    telescope a (n+1) r = telescope a n r + coefficient (n+1) * r ^ (2*(n+1)) * a (n+1) r := by
  rw [telescope, Finset.sum_range_succ, telescope]

theorem telescope_zero (a : ℕ → ℝ → ℝ) (r : ℝ) : telescope a 0 r = a 0 r := by
  simp [telescope, coefficient]

theorem hasDerivAt_telescope {a : ℕ → ℝ → ℝ} {r : ℝ}
    (ha : ∀ n, HasDerivAt (a n) (-(r/2) * a (n+1) r) r) (n : ℕ) :
    HasDerivAt (telescope a n) (-(coefficient n/2) * r ^ (2*n+1) * a (n+1) r) r := by
  induction n with
  | zero =>
    rw [show telescope a 0 = a 0 from funext (telescope_zero a)]
    convert ha 0 using 1
    rw [coefficient]
    ring
  | succ n ih =>
    rw [show telescope a (n+1) = _ from funext (telescope_succ a n)]
    have ht := (((hasDerivAt_id' r).pow (2*(n+1))).const_mul (coefficient (n+1))).mul (ha (n+1))
    convert ih.add ht using 1
    simp only [Pi.pow_apply, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ,
      show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * (n+1) = 2 * n + 2 by omega,
      coefficient, pow_succ]
    field_simp
    ring

theorem tendsto_telescope {a : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (ha : ∀ n, Tendsto (a n) (𝓝[>] 0) (𝓝 (b n))) (n : ℕ) :
    Tendsto (telescope a n) (𝓝[>] 0) (𝓝 (b 0)) := by
  induction n with
  | zero =>
    rw [show telescope a 0 = a 0 from funext (telescope_zero a)]
    exact ha 0
  | succ n ih =>
    rw [show telescope a (n+1) = _ from funext (telescope_succ a n)]
    have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := ih.add (((hr.pow (2*(n+1))).const_mul (coefficient (n+1))).mul (ha (n+1)))
    simpa [zero_pow (by omega : 2*(n+1) ≠ 0)] using h

end Kirchhoff.Weights.Domains.Radial
