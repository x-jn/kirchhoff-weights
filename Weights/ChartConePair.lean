module

public import Weights.ChartCone
public import Weights.KernelSmooth
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Pairing the moving radial kernel with chart data

A fixed compact set of finite chart measure containing the supports in
the integration variable suffices. The regularity is joint in the L²
datum, centre and radius. Integrating from zero preserves the same
differentiability in the datum and centre.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Radial

open Set MeasureTheory Filter Function
open scoped ContDiff ENat RealInnerProductSpace

variable {d k m : ℕ} {G : Space d → Space d →L[ℝ] Space d}
  {V : Set (Space d)} {a : Space d} (R : Radial G V a)
  {ν : Measure (Space d)} {s : Set (Space d)} {A : Space d × Space d → ℝ}

theorem contDiff_scaledPair (hg : ContDiffOn ℝ ∞ G V)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u, u⟫)
    (θ : Domains.Radial.Profile) (hk : k < m)
    (ha : ContDiffOn ℝ k A R.D) (hs : tsupport A ⊆ R.D)
    (hc : IsCompact s) (hν : ν s ≠ ⊤) (hv : ∀ x y, y ∉ s → A (x,y) = 0) :
    ContDiff ℝ k (fun p : (Lp ℝ 2 ν × Space d) × ℝ =>
      ∫ y, A (p.1.2,y) * scaled R.q θ m (p.2,p.1.2,y) * p.1.1 y ∂ν) := by
  let φ := fun q : ((Lp ℝ 2 ν × Space d) × ℝ) × Space d => (q.1.2,q.1.1.2,q.2)
  have hφ : ContDiff ℝ k φ := by
    unfold φ
    fun_prop
  have hK := (R.contDiff_mul_scaled hg hp θ hk ha hs).comp hφ
  refine KernelSmooth.contDiff_pair (n := (k : ℕ∞)) (ν := ν)
    (u := fun p : (Lp ℝ 2 ν × Space d) × ℝ => p.1.1) hK (by fun_prop) ?_
  intro p
  refine ⟨s, hc, hν, Eventually.of_forall ?_⟩
  intro q y hy
  simp only [comp_apply, φ, hv q.1.2 y hy, zero_mul]

theorem contDiff_scaledIntegral (hg : ContDiffOn ℝ ∞ G V)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u, u⟫)
    (θ : Domains.Radial.Profile) (hk : k < m)
    (ha : ContDiffOn ℝ k A R.D) (hs : tsupport A ⊆ R.D)
    (hc : IsCompact s) (hν : ν s ≠ ⊤) (hv : ∀ x y, y ∉ s → A (x,y) = 0) (b : ℝ) :
    ContDiff ℝ k (fun p : Lp ℝ 2 ν × Space d =>
      ∫ r in (0 : ℝ)..b, ∫ y, A (p.2,y) * scaled R.q θ m (r,p.2,y) * p.1 y ∂ν) :=
  ContDiff.parametric_intervalIntegral (n := (k : ℕ∞)) (μ := volume) (a := 0) (b := b)
    (R.contDiff_scaledPair hg hp θ hk ha hs hc hν hv)

end Kirchhoff.Weights.Domains.Chart.Radial
