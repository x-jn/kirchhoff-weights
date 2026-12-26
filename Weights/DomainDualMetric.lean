module

public import Weights.DomainCometric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Dualizing the metric in coordinates
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace DualMetric

variable {d : ℕ} {A B D : Space d →L[ℝ] Space d}

theorem invertible (hp : ∀ u, u ≠ 0 → 0 < ⟪A u,u⟫) : A.IsInvertible := by
  have hi : Injective A.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun u hu => ?_
    by_contra h
    have hh := hp u h
    rw [show A u = 0 from hu,inner_zero_left] at hh
    exact hh.false
  have h : Bijective A.toLinearMap := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap h).toContinuousLinearEquiv,rfl⟩

theorem apply_inverse (h : A.IsInvertible) (u : Space d) : A (A.inverse u) = u :=
  (h.inverse_apply_eq.mp rfl).symm

theorem symmetric (h : A.IsInvertible) (hs : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫)
    (u v : Space d) : ⟪A.inverse u,v⟫ = ⟪u,A.inverse v⟫ := by
  simpa only [apply_inverse h] using (hs (A.inverse u) (A.inverse v)).symm

theorem positive (hp : ∀ u, u ≠ 0 → 0 < ⟪A u,u⟫)
    (u : Space d) (hu : u ≠ 0) : 0 < ⟪A.inverse u,u⟫ := by
  have h := invertible hp
  have hn : A.inverse u ≠ 0 := fun hz => hu ((h.inverse_apply_eq.mp hz).trans (map_zero _))
  rw [real_inner_comm]
  simpa only [apply_inverse h] using hp _ hn

theorem transform (hA : ∀ u, u ≠ 0 → 0 < ⟪A u,u⟫)
    (hB : ∀ u, u ≠ 0 → 0 < ⟪B u,u⟫)
    (h : ∀ u v, ⟪A (D u), D v⟫ = ⟪B u,v⟫)
    (u v : Space d) :
    ⟪B.inverse (D.adjoint u),D.adjoint v⟫ = ⟪A.inverse u,v⟫ := by
  have hi : Injective D.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun w hw => ?_
    by_contra hne
    have hh := hB w hne
    rw [← h,show D w = 0 from hw,inner_zero_right] at hh
    exact hh.false
  have he : D (B.inverse (D.adjoint u)) = A.inverse u := by
    symm
    apply (invertible hA).inverse_apply_eq.mpr
    apply ext_inner_right ℝ
    intro z
    obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hi z
    rw [← show D w = z from hw,h,apply_inverse (invertible hB),
      ContinuousLinearMap.adjoint_inner_left]
  rw [ContinuousLinearMap.adjoint_inner_right,he]

theorem smooth {G : Space d → Space d →L[ℝ] Space d} {V : Set (Space d)}
    (hg : ContDiffOn ℝ ∞ G V)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u,u⟫) :
    ContDiffOn ℝ ∞ (fun x => (G x).inverse) V :=
  fun x hx => (invertible (hp x hx)).contDiffAt_map_inverse.comp_contDiffWithinAt x (hg x hx)

end DualMetric

end Kirchhoff.Weights.Domains.Chart
