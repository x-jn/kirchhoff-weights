module

public import Damping.FrictionBasis
public import Damping.FrictionBlowup

@[expose] public section

/-!
# All radii on the selected initial pair

The domain of exp(r A^(1/(2 s))) is expressed by the existence of an
actual image vector under the diagonal multiplier in the normalized
Dirichlet basis. This section proves the precise weighted sum criterion.
-/

noncomputable section
open Kirchhoff

namespace Damping.Friction

/-- Domain of the exponential of a fractional Dirichlet power. -/
def ExpDomain (s r : ℝ) (x : StringSpace) : Prop :=
  ∃ y : StringSpace, ∀ n, sineBasis.repr y n =
    Real.exp (r * Kirchhoff.freq n ^ (1/s)) * sineBasis.repr x n

/-- All Gevrey orders strictly above one and every radius at each order. -/
def AllRadii (a : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r →
    Summable (fun n : ℕ => Real.exp (2*r*(n:ℝ)^(1/s)) * a n ^ 2)

theorem exp_domain_iff (s r : ℝ) (x : StringSpace) :
    ExpDomain s r x ↔
      Summable (fun n : ℕ => Real.exp (2*r*(n:ℝ)^(1/s)) * sineCoord x n ^ 2) := by
  rw [← summable_nat_add_iff 1]
  have he : (fun n : ℕ => Real.exp (2*r*((n+1:ℕ):ℝ)^(1/s)) * sineCoord x (n+1) ^ 2) =
      (fun n => (Real.exp (r * Kirchhoff.freq n ^ (1/s)) * sineBasis.repr x n)^2) := by
    funext n
    rw [sineCoord_succ, show ((n+1:ℕ):ℝ) = Kirchhoff.freq n by simp [Kirchhoff.freq],
      mul_pow, sq (Real.exp _), ← Real.exp_add, mul_assoc, two_mul]
  rw [he]
  constructor
  · rintro ⟨y,hy⟩
    simp_rw [← hy]
    exact (Dirichlet.hasSum_repr_sq sineBasis y).summable
  · exact Dirichlet.repr_onto sineBasis

theorem AllRadii.vel {a : ℕ → ℝ} (h : AllRadii a) (k : ℝ) :
    AllRadii (Friction.vel k a) := by
  intro s hs r hr
  refine ((h s hs r hr).mul_left (k^2)).congr ?_
  intro n
  unfold Friction.vel
  ring

theorem AllRadii.domain {x : StringSpace} (h : AllRadii (sineCoord x))
    (s : ℝ) (hs : 1 < s) (r : ℝ) (hr : 0 < r) : ExpDomain s r x :=
  (exp_domain_iff s r x).mpr (h s hs r hr)

theorem AllRadii.gevrey {a : ℕ → ℝ} (h : AllRadii a) (s : ℝ) (hs : 1 < s) :
    Damping.String.Gevrey s a := ⟨1,zero_lt_one,h s hs 1 zero_lt_one⟩

end Damping.Friction
