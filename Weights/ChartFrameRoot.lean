module

public import Weights.DomainTests
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# A continuous square root of a real cometric

The real matrix functional calculus, in the Euclidean operator norm,
transports to the space of endomorphisms of the real chart model. This
works also on the boundary of the positive cone. Strict positivity is
needed only to deduce that the resulting frame is onto.
-/

@[expose] public section

noncomputable section

open Set
open scoped RealInnerProductSpace ContDiff

namespace Kirchhoff.Weights.Domains.Chart

variable {d : ℕ} {V : Set (Space d)}

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_continuous_sqrt (G : Space d → Space d →L[ℝ] Space d)
    (hg : ContinuousOn G V) (hp : ∀ z ∈ V, (G z).IsPositive) :
    ∃ B : Space d → Space d →L[ℝ] Space d, ContinuousOn B V ∧
      ∀ z ∈ V, (B z).IsPositive ∧ B z * B z = G z := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
  have hL : Continuous L :=
    L.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hL' : Continuous L.symm :=
    L.symm.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hpos (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ M ↔ (L M).IsPositive := by
    rw [Matrix.nonneg_iff_posSemidef, ← Matrix.isPositive_toEuclideanLin_iff]
    rfl
  let A := L.symm ∘ G
  have ha (z : Space d) : L (A z) = G z := L.apply_symm_apply _
  have hn (z : Space d) (hz : z ∈ V) : 0 ≤ A z := by
    rw [hpos, ha]
    exact hp z hz
  have hc : ContinuousOn A V := hL'.comp_continuousOn hg
  have hs : ContinuousOn (CFC.sqrt ∘ A) V := CFC.continuousOn_sqrt.comp hc hn
  refine ⟨L ∘ CFC.sqrt ∘ A, hL.comp_continuousOn hs, ?_⟩
  intro z hz
  refine ⟨(hpos _).mp (CFC.sqrt_nonneg _), ?_⟩
  change L (CFC.sqrt (A z)) * L (CFC.sqrt (A z)) = G z
  rw [← map_mul, CFC.sqrt_mul_sqrt_self (A z) (hn z hz), ha]

theorem exists_frame_of_continuousOn (G : Space d → Space d →L[ℝ] Space d)
    (hg : ContinuousOn G V)
    (hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫) :
    ∃ B : Space d → Space d →L[ℝ] Space d, ContinuousOn B V ∧
      (∀ z ∈ V, ∀ u v, ⟪B z u,B z v⟫ = ⟪G z u,v⟫) ∧
      ∀ z ∈ V, Function.Surjective (B z) := by
  have hg' (z : Space d) (hz : z ∈ V) : (G z).IsPositive := by
    refine ((G z).isPositive_iff).mpr ⟨hs z hz, ?_⟩
    intro u
    by_cases hu : u = 0
    · rw [hu, map_zero, inner_zero_left]
    · exact (hp z hz u hu).le
  obtain ⟨B,hc,hb⟩ := exists_continuous_sqrt G hg hg'
  have hpair (z : Space d) (hz : z ∈ V) (u v : Space d) : ⟪B z u,B z v⟫ = ⟪G z u,v⟫ := by
    rw [← (hb z hz).1.inner_left_eq_inner_right]
    change ⟪(B z * B z) u,v⟫ = _
    rw [(hb z hz).2]
  refine ⟨B,hc,hpair,?_⟩
  intro z hz
  have hinj : Function.Injective (B z).toLinearMap := by
    intro u v huv
    by_contra hne
    have h := hp z hz (u-v) (sub_ne_zero.mpr hne)
    change B z u = B z v at huv
    rw [← hpair z hz, map_sub, huv, sub_self, inner_zero_left] at h
    exact lt_irrefl _ h
  exact LinearMap.injective_iff_surjective.mp hinj

end Kirchhoff.Weights.Domains.Chart
