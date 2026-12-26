module

public import Damping.FrictionDirichlet
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# Strong solutions in the graph topology

The solution class of formula (4.3) can be tested directly on the single
path U, using derivatives within the time interval, and graph norms on
the domains. In particular the identification of the derivative of √A U
with √A U' is a consequence of the regularity in that formula.
-/

noncomputable section
open Set Kirchhoff.Dirichlet
open scoped ContDiff

namespace Damping.Friction

variable {J : Set ℝ} {ε : ℝ} {x y : StringSpace}
  {U V W D B A : ℝ → StringSpace}

/-- Formula (4.3) and the equation. The graph norm on a power domain is
the induced norm from the product of two copies of the real L² space. -/
def IsStrong (ε : ℝ) (J : Set ℝ) (x y : StringSpace) (U : ℝ → StringSpace) : Prop :=
  0 ∈ J ∧ U 0 = x ∧ derivWithin U J 0 = y ∧ ContDiffOn ℝ 2 U J ∧
  ∃ D A : ℝ → StringSpace,
    ContDiffOn ℝ 1 (fun t => (U t, D t)) J ∧ ContinuousOn (fun t => (U t, A t)) J ∧
    (∀ t ∈ J, Power (1/2) (U t) (D t) ∧ Power 1 (U t) (A t)) ∧
    ∀ t ∈ J, ε • derivWithin (derivWithin U J) J t + derivWithin U J t +
      (1 + ‖D t‖^2) • A t = 0

theorem half_derivative (hJ : UniqueDiffOn ℝ J)
    (hp : ∀ t ∈ J, Power (1/2) (U t) (D t))
    (hu : DifferentiableOn ℝ U J) (hd : DifferentiableOn ℝ D J)
    (t : ℝ) (ht : t ∈ J) :
    Power (1/2) (derivWithin U J t) (derivWithin D J t) := by
  rw [half_iff]
  intro n
  have hU := (coeff_deriv sineCoord n (hu t ht).hasDerivWithinAt).const_mul (n:ℝ)
  have hD := coeff_deriv sineCoord n (hd t ht).hasDerivWithinAt
  have he (s : ℝ) (hs : s ∈ J) :
      coeff sineCoord D s n = (n:ℝ) * coeff sineCoord U s n :=
    half_iff.mp (hp s hs) n
  exact (hD.derivWithin (hJ t ht)).symm.trans
    ((hU.congr he (he t ht)).derivWithin (hJ t ht))

theorem IsStrong.dirichlet (h : IsStrong ε J x y U) (hJ : UniqueDiffOn ℝ J) :
    ∃ D A, DirichletStrong ε J x y U (derivWithin U J)
      (derivWithin (derivWithin U J) J) D (derivWithin D J) A := by
  obtain ⟨hstart,hx,hy,hU,D,A,hD,hA,hg,he⟩ := h
  have hud : DifferentiableOn ℝ U J := hU.differentiableOn (by norm_num)
  have hV : ContDiffOn ℝ 1 (derivWithin U J) J := hU.derivWithin hJ (by norm_num)
  have hv := (contDiffOn_one_iff_derivWithin hJ).mp hV
  have hD' : ContDiffOn ℝ 1 D J := hD.snd
  have hd := (contDiffOn_one_iff_derivWithin hJ).mp hD'
  refine ⟨D,A,hstart,⟨hx,hy⟩,?_,fun t ht => (hud t ht).hasDerivWithinAt,
    fun t ht => (hv.1 t ht).hasDerivWithinAt, fun t ht => (hd.1 t ht).hasDerivWithinAt,
    hv.2,hd.2,hA.snd,he⟩
  exact fun t ht => ⟨(hg t ht).1,
    half_derivative hJ (fun r hr => (hg r hr).1) hud hd.1 t ht, (hg t ht).2⟩

private theorem smooth_one {U V : ℝ → StringSpace} (hJ : UniqueDiffOn ℝ J)
    (hd : ∀ t ∈ J, HasDerivWithinAt U (V t) J t)
    (hc : ContinuousOn V J) : ContDiffOn ℝ 1 U J :=
  (contDiffOn_one_iff_derivWithin hJ).mpr
    ⟨fun t ht => (hd t ht).differentiableWithinAt,
      hc.congr (fun t ht => (hd t ht).derivWithin (hJ t ht))⟩

theorem DirichletStrong.isStrong (h : DirichletStrong ε J x y U V W D B A)
    (hJ : UniqueDiffOn ℝ J) : IsStrong ε J x y U := by
  have hu (t : ℝ) (ht : t ∈ J) := (h.dU t ht).derivWithin (hJ t ht)
  have hv (t : ℝ) (ht : t ∈ J) :=
    ((h.dV t ht).congr hu (hu t ht)).derivWithin (hJ t ht)
  have hV := smooth_one hJ h.dV h.contW
  have hD := smooth_one hJ h.dD h.contB
  have hU : ContDiffOn ℝ 2 U J := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_derivWithin hJ]
    exact ⟨fun t ht => (h.dU t ht).differentiableWithinAt,
      by simp, hV.congr hu⟩
  refine ⟨h.start,h.data.1,(hu 0 h.start).trans h.data.2,hU,D,A,
    (hU.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).prodMk hD,
    hU.continuousOn.prodMk h.contA,
    fun t ht => ⟨(h.graphs t ht).1, (h.graphs t ht).2.2⟩, ?_⟩
  intro t ht
  rw [hv t ht, hu t ht]
  exact h.equation t ht

theorem isStrong_iff (hJ : UniqueDiffOn ℝ J) :
    IsStrong ε J x y U ↔ ∃ V W D B A, DirichletStrong ε J x y U V W D B A := by
  constructor
  · intro h
    obtain ⟨D,A,H⟩ := h.dirichlet hJ
    exact ⟨_,_,D,_,A,H⟩
  · rintro ⟨V,W,D,B,A,h⟩
    exact h.isStrong hJ

end Damping.Friction
