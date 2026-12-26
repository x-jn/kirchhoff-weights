module

public import Damping.FrictionStrong
public import Damping.FrictionBasis

@[expose] public section

/-!
# The strong solution class for constant friction on (0,π)

The solution class used in the Ghisi–Gobbino survey (4.3) is encoded
in graph coordinates. The ambient space is the real Lebesgue space.
The graph of A is the closure of the classical negative second derivative
with zero boundary values by Dirichlet.closure_classicalGraph.
-/

noncomputable section
open Set Kirchhoff.Dirichlet

namespace Damping.Friction

variable {ε : ℝ} {J : Set ℝ} {x v d b a : StringSpace}
  {U V W D B A : ℝ → StringSpace}

theorem half_iff :
    Power (1/2) x d ↔ ∀ n : ℕ, sineCoord d n = (n:ℝ) * sineCoord x n := by
  have h : Power (1/2) x d ↔
      ∀ n, Kirchhoff.sineBasis.repr d n =
        Kirchhoff.freq n * Kirchhoff.sineBasis.repr x n := by
    simp only [Power, Kirchhoff.Dirichlet.Diagonal, show (2:ℝ)*(1/2) = 1 by norm_num,
      Real.rpow_one]
  rw [h]
  constructor
  · intro h n
    cases n with
    | zero => simp
    | succ n => simpa only [sineCoord_succ, Nat.cast_add, Nat.cast_one, Kirchhoff.freq] using h n
  · intro h n
    simpa only [sineCoord_succ, Nat.cast_add, Nat.cast_one, Kirchhoff.freq] using h (n+1)

theorem full_iff :
    Power 1 x a ↔ ∀ n : ℕ, sineCoord a n = (n:ℝ)^2 * sineCoord x n := by
  have h : Power 1 x a ↔
      ∀ n, Kirchhoff.sineBasis.repr a n =
        Kirchhoff.freq n ^ 2 * Kirchhoff.sineBasis.repr x n := by
    simp only [Power, Kirchhoff.Dirichlet.Diagonal, mul_one, Real.rpow_two]
  rw [h]
  constructor
  · intro h n
    cases n with
    | zero => simp
    | succ n => simpa only [sineCoord_succ, Nat.cast_add, Nat.cast_one, Kirchhoff.freq] using h n
  · intro h n
    simpa only [sineCoord_succ, Nat.cast_add, Nat.cast_one, Kirchhoff.freq] using h (n+1)

theorem diagonal_iff :
    Damping.Friction.Diagonal sineCoord x v d b a ↔
      Power (1/2) x d ∧ Power (1/2) v b ∧ Power 1 x a := by
  rw [half_iff, half_iff, full_iff]
  exact ⟨fun h => ⟨h.sqrtU, h.sqrtV, h.fullU⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

/-- Vector equation and derivatives in real L². In the graph of √A,
the derivative of the pair (U,D) is (V,B). The graph of A contains
the continuous pair (U,A) on the entire time interval. -/
structure DirichletStrong (ε : ℝ) (J : Set ℝ) (x v : StringSpace)
    (U V W D B A : ℝ → StringSpace) : Prop where
  start : 0 ∈ J
  data : U 0 = x ∧ V 0 = v
  graphs : ∀ t ∈ J, Power (1/2) (U t) (D t) ∧
    Power (1/2) (V t) (B t) ∧ Power 1 (U t) (A t)
  dU : ∀ t ∈ J, HasDerivWithinAt U (V t) J t
  dV : ∀ t ∈ J, HasDerivWithinAt V (W t) J t
  dD : ∀ t ∈ J, HasDerivWithinAt D (B t) J t
  contW : ContinuousOn W J
  contB : ContinuousOn B J
  contA : ContinuousOn A J
  equation : ∀ t ∈ J, ε • W t + V t + (1 + ‖D t‖^2) • A t = 0

theorem dirichlet_iff :
    DirichletStrong ε J x v U V W D B A ↔
      Strong sineCoord ε J (sineCoord x) (sineCoord v) U V W D B A := by
  constructor
  · intro h
    exact ⟨h.start, ⟨rfl,rfl⟩, by rw [h.data.1], by rw [h.data.2],
      fun t ht => diagonal_iff.mpr (h.graphs t ht),
      h.dU, h.dV, h.dD, h.contW, h.contB, h.contA, h.equation⟩
  · intro h
    exact ⟨h.start, ⟨sineCoord.injective (lp.ext h.initialU),
      sineCoord.injective (lp.ext h.initialV)⟩,
      fun t ht => diagonal_iff.mp (h.diag t ht),
      h.dU, h.dV, h.dD, h.contW, h.contB, h.contA, h.equation⟩

theorem DirichletStrong.toPhysical (h : DirichletStrong ε J x v U V W D B A)
    (he : 0 < ε) :
    Physical ε J (sineCoord x) (sineCoord v) (coeff sineCoord U) (coeff sineCoord V) :=
  (dirichlet_iff.mp h).toPhysical he

/-- Smooth initial vectors are in the domains of all nonnegative real
powers, including the zeroth power. -/
theorem smooth_domains (h : Damping.String.SmoothData (sineCoord x))
    (q : ℝ) (hq : 0 ≤ q) : ∃ y, Power q x y := by
  rcases hq.eq_or_lt with rfl | hq
  · exact ⟨x, diagonal_zero Kirchhoff.sineBasis x⟩
  · exact (power_domain_iff x q).mpr (h q hq)

end Damping.Friction
