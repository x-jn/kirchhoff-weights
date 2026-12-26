module

public import Weights.ClusterFlux

@[expose] public section

/-!
# Second derivative of the actual stiffness

Only a second frequency moment is used. The elementary curvature
estimate permits either sign of the second parameter.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]

def curvatureAt (β : ℝ) (p z : Curves Ω) (j : ι) :=
  2 * average (ν j) (first (p j) *
    (first (field ν β p z j) * second (z j) + first (z j) * second (field ν β p z j)))

def curvature (β : ℝ) (p z : Curves Ω) := ∑ j, curvatureAt ν β p z j

omit [Fintype ι] in
theorem fluxAt_eq (p z : Curves Ω) (j : ι) :
    fluxAt ν p z j = 2 * average (ν j) (first (p j) * (first (z j) * second (z j))) := by
  rw [fluxAt,slope,← smul_eq_mul (2 : ℝ),← map_smul]
  apply congrArg (average (ν j))
  apply ContinuousMap.ext
  intro q
  change (p j q).1 * (z j q).2 * (z j q).1 + (z j q).1 * ((p j q).1 * (z j q).2) =
    2 * ((p j q).1 * ((z j q).1 * (z j q).2))
  ring

theorem curvature_scalar {H A c r d : ℝ} (hH : 1 ≤ H) (hc : |c| ≤ H)
    (hA : r^2 ≤ A) (hd : |d| ≤ 2*|r|) (x v : ℝ) :
    |2 * (r * (r * v * v + x * (-r*c*x - d*v)))| ≤
      2*(H+1)*A*(x^2 + v^2) := by
  have h0 := zero_le_one.trans hH
  have hA0 := (sq_nonneg r).trans hA
  have hm : |v^2 - c*x^2| ≤ H*(x^2 + v^2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg v),abs_mul,abs_of_nonneg (sq_nonneg x)]
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg x),
      mul_le_mul_of_nonneg_right hH (sq_nonneg v)]
  have hn : |2*x*v| ≤ x^2+v^2 :=
    abs_le.mpr ⟨by linarith [sq_nonneg (x+v)], by linarith [sq_nonneg (x-v)]⟩
  have hh : |r*d| ≤ 2*A := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hd (abs_nonneg r)).trans ?_
    rw [← mul_assoc, mul_comm |r|, mul_assoc, ← sq, sq_abs]
    exact mul_le_mul_of_nonneg_left hA zero_le_two
  rw [show 2 * (r * (r * v * v + x * (-r*c*x - d*v))) =
    2*r^2*(v^2-c*x^2) - (r*d)*(2*x*v) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul (r*d),abs_of_nonneg (show 0 ≤ 2*r^2 by positivity)]
  exact (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hA zero_le_two) hm (abs_nonneg _) (by positivity))
    (mul_le_mul hh hn (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem curvatureAt_bound {β H A : ℝ} (p z : Curves Ω) (j : ι) (hH : 1 ≤ H)
    (hc : |coefficient ν β z| ≤ H)
    (hA : ∀ᵐ q ∂ν j, (p j q).1^2 ≤ A)
    (hd : ∀ᵐ q ∂ν j, |(p j q).2| ≤ 2*|(p j q).1|) :
    |curvatureAt ν β p z j| ≤ 2*(H+1)*A*(position2 ν z j + velocity2 ν z j) := by
  rw [curvatureAt,← smul_eq_mul (2 : ℝ),← map_smul]
  apply packet_domination
  filter_upwards [hA,hd] with q hq hq'
  change |2 * ((p j q).1 * ((field ν β p z j q).1 * (z j q).2 +
    (z j q).1 * (field ν β p z j q).2))| ≤ _
  rw [field, frozen_apply]
  exact curvature_scalar hH hc hq hq' _ _

variable {ν} {β t : ℝ} {p : Curves Ω} {Z : ℝ → Curves Ω} {J : Set ℝ}

theorem OnArc.fluxAt_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) (j : ι) :
    HasDerivWithinAt (fun u => fluxAt ν p (Z u) j) (curvatureAt ν β p (Z t) j) J t := by
  have hx := (first (Ω := Ω j)).hasFDerivAt.comp_hasDerivWithinAt t (h.at_label ht j)
  have hv := (second (Ω := Ω j)).hasFDerivAt.comp_hasDerivWithinAt t (h.at_label ht j)
  have ha := ((hx.mul hv).const_mul (first (p j)))
  have hb := (average (ν j)).hasFDerivAt.comp_hasDerivWithinAt t ha
  simp_rw [fluxAt_eq]
  exact hb.const_mul 2

theorem OnArc.flux_deriv (h : OnArc ν β p Z J) (ht : t ∈ J) :
    HasDerivWithinAt (fun u => flux ν p (Z u)) (curvature ν β p (Z t)) J t :=
  HasDerivWithinAt.fun_sum (A := fun j u => fluxAt ν p (Z u) j)
    (fun j _ => h.fluxAt_deriv ht j)

end Kirchhoff.Weights.Cluster
