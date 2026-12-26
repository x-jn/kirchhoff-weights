module

public import Weights.DomainCoordinate
public import Weights.DomainChartChain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fundamental differential identity for the chart parametrix

This computation takes place strictly inside one smooth coordinate patch.
Boundary terms are treated separately by the support of the test functions.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {G : Space d → Space d →L[ℝ] Space d}
  {b : Space d → Space d} {q A : Space d × Space d → ℝ} {z : Space d × Space d}

def scalar (q : Space d × Space d → ℝ) (θ : Shape) (r : ℝ) (z : Space d × Space d) : ℝ :=
  core (fun y => q (z.1,y)) θ r z.2

def scalarPrime (q : Space d × Space d → ℝ) (θ : Shape) (r : ℝ) (z : Space d × Space d) : ℝ :=
  corePrime (fun y => q (z.1,y)) θ r z.2

def scalarDerivative (q : Space d × Space d → ℝ) (θ : Shape) (r : ℝ)
    (z : Space d × Space d) : ℝ :=
  coreDerivative (fun y => q (z.1,y)) θ r z.2

theorem smoothAt_slice (ha : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (fun y => A (z.1,y)) z.2 :=
  ha.comp z.2 (f := fun y => (z.1,y)) (contDiffAt_const.prodMk contDiffAt_id)

theorem dy_primitive (ha : ContDiffAt ℝ ∞ A z) (hq : ContDiffAt ℝ ∞ q z)
    (θ : Shape) (r : ℝ) (i : Fin d) :
    dy i (A * scalar q θ.primitive r) z =
      dy i A z * scalar q θ.primitive r z -
      dy i q z * ((r ^ 2)⁻¹ * A z * scalar q θ r z) := by
  let f := fun y => A (z.1,y)
  let g := fun y => q (z.1,y)
  have hf : ContDiffAt ℝ ∞ f z.2 := smoothAt_slice ha
  have hg : ContDiffAt ℝ ∞ g z.2 := smoothAt_slice hq
  change partialD i (f * core g θ.primitive r) z.2 =
    partialD i f z.2 * core g θ.primitive r z.2 -
    partialD i g z.2 * ((r ^ 2)⁻¹ * f z.2 * core g θ r z.2)
  rw [partial_mul_at hf (core_smooth_at hg _ _),
    partial_primitive (hg.differentiableAt (by simp))]
  ring

theorem dy_dy_primitive (ha : ContDiffAt ℝ ∞ A z) (hq : ContDiffAt ℝ ∞ q z)
    (θ : Shape) (r : ℝ) (i j : Fin d) :
    dy j (dy i (A * scalar q θ.primitive r)) z =
      dy j (dy i A) z * scalar q θ.primitive r z -
      dy j (dy i q) z * ((r ^ 2)⁻¹ * A z * scalar q θ r z) -
      (dy i q z * dy j A z + dy i A z * dy j q z) * ((r ^ 2)⁻¹ * scalar q θ r z) -
      (dy i q z * dy j q z) * ((r ^ 2)⁻¹ ^ 2 * A z * scalarPrime q θ r z) := by
  let f := fun y => A (z.1,y)
  let g := fun y => q (z.1,y)
  have hf : ContDiffAt ℝ ∞ f z.2 := smoothAt_slice ha
  have hg : ContDiffAt ℝ ∞ g z.2 := smoothAt_slice hq
  change partialD j (partialD i (f * core g θ.primitive r)) z.2 =
    partialD j (partialD i f) z.2 * core g θ.primitive r z.2 -
    partialD j (partialD i g) z.2 * ((r ^ 2)⁻¹ * f z.2 * core g θ r z.2) -
    (partialD i g z.2 * partialD j f z.2 + partialD i f z.2 * partialD j g z.2) *
      ((r ^ 2)⁻¹ * core g θ r z.2) -
    (partialD i g z.2 * partialD j g z.2) * ((r ^ 2)⁻¹ ^ 2 * f z.2 * corePrime g θ r z.2)
  rw [mixed_mul_at hf (core_smooth_at hg _ _), mixed_primitive hg,
    partial_primitive (hg.differentiableAt (by simp)), partial_primitive (hg.differentiableAt (by simp))]
  ring

theorem applyY_primitive (ha : ContDiffAt ℝ ∞ A z) (hq : ContDiffAt ℝ ∞ q z)
    (hs : ∀ u v, ⟪G z.2 u,v⟫ = ⟪u,G z.2 v⟫)
    (he : ⟪G z.2 (grad₂ q z),grad₂ q z⟫ = 4 * q z)
    (b : Space d → Space d) (θ : Shape) (r : ℝ) :
    applyY G b (A * scalar q θ.primitive r) z =
      applyY G b A z * scalar q θ.primitive r z +
      (2 * flowY G q A z - A z * applyY G b q z) * ((r ^ 2)⁻¹ * scalar q θ r z) +
      4 * q z * ((r ^ 2)⁻¹ ^ 2 * A z * scalarPrime q θ r z) := by
  have hij (i j : Fin d) :
      G z.2 (dir j) i * dy j (dy i (A * scalar q θ.primitive r)) z =
      G z.2 (dir j) i * dy j (dy i A) z * scalar q θ.primitive r z -
      G z.2 (dir j) i * dy j (dy i q) z * ((r ^ 2)⁻¹ * A z * scalar q θ r z) -
      G z.2 (dir j) i * dy i q z * dy j A z * ((r ^ 2)⁻¹ * scalar q θ r z) -
      G z.2 (dir j) i * dy i A z * dy j q z * ((r ^ 2)⁻¹ * scalar q θ r z) -
      G z.2 (dir j) i * dy i q z * dy j q z *
        ((r ^ 2)⁻¹ ^ 2 * A z * scalarPrime q θ r z) := by
    rw [dy_dy_primitive ha hq]
    ring
  have hi (i : Fin d) :
      b z.2 i * dy i (A * scalar q θ.primitive r) z =
      b z.2 i * dy i A z * scalar q θ.primitive r z -
      b z.2 i * dy i q z * ((r ^ 2)⁻¹ * A z * scalar q θ r z) := by
    rw [dy_primitive ha hq]
    ring
  have hflow : flowY G q A z = ⟪G z.2 (grad₂ q z),grad₂ A z⟫ := by
    rw [flowY_eq G q (ha.differentiableAt (by simp)), cometric_pair]
  have hsym : ⟪G z.2 (grad₂ A z),grad₂ q z⟫ = ⟪G z.2 (grad₂ q z),grad₂ A z⟫ :=
    (hs _ _).trans (real_inner_comm _ _)
  rw [applyY_eq, applyY_eq, applyY_eq]
  simp_rw [hij, hi, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← cometric_pair G A q z, ← cometric_pair G q A z, ← cometric_pair G q q z,
    he, hsym, hflow]
  ring

theorem scale_equation (ha : ContDiffAt ℝ ∞ A z) (hq : ContDiffAt ℝ ∞ q z)
    (hs : ∀ u v, ⟪G z.2 u,v⟫ = ⟪u,G z.2 v⟫)
    (he : ⟪G z.2 (grad₂ q z),grad₂ q z⟫ = 4 * q z)
    (b : Space d → Space d) (θ : Shape) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    A z * scalarDerivative q θ r z + (2 * (j : ℝ) / r) * (A z * scalar q θ r z) =
      (flowY G q A z + (-(applyY G b q z / 2) - d + 2*(j : ℝ)) * A z) *
        scalar q θ r z / r + (r / 2) *
        (applyY G b A z * scalar q θ.primitive r z - applyY G b (A * scalar q θ.primitive r) z) := by
  have hd : scalarDerivative q θ r z =
      - (r⁻¹ * (d * scalar q θ r z + 2 * q z * (r ^ 2)⁻¹ * scalarPrime q θ r z)) := rfl
  rw [hd, applyY_primitive ha hq hs he]
  field_simp
  ring

end Kirchhoff.Weights.Domains.Chart
