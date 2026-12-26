module

public import Weights.DomainMetric
public import Weights.DomainLocalCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Density and divergence in a local Laplace expression

With cometric G and volume density ρ, the i-th column field is G eᵢ.
The divergence of this field gives the first order coefficient of the
operator. Multiplying by a smooth compactly supported scalar preserves
the test space after taking that divergence.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open Set Filter Function
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {V : Set (Space d)} {x : Space d}
  {G : Space d → Space d →L[ℝ] Space d} {ρ : Space d → ℝ}

/-- The first-order coefficients of the divergence form Laplacian. -/
def driftField (G : Space d → Space d →L[ℝ] Space d) (ρ : Space d → ℝ)
    (x : Space d) : Space d :=
  WithLp.toLp 2 (fun i => (∑ j, partialD j (fun y => ρ y * G y (dir i) j) x) / ρ x)

theorem driftField_apply (G : Space d → Space d →L[ℝ] Space d) (ρ : Space d → ℝ)
    (x : Space d) (i : Fin d) :
    driftField G ρ x i = (∑ j, partialD j (fun y => ρ y * G y (dir i) j) x) / ρ x := rfl

theorem column_smooth (hG : ContDiffOn ℝ ∞ G V) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun x => G x (dir i) j) V :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.fun_comp_contDiffOn
    (hG.clm_apply (contDiffOn_const (c := dir i)))

theorem driftField_smooth (ho : IsOpen V) (hG : ContDiffOn ℝ ∞ G V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hp : ∀ y ∈ V, 0 < ρ y) :
    ContDiffOn ℝ ∞ (driftField G ρ) V := by
  refine contDiffOn_euclidean.mpr fun i => ?_
  simp only [driftField_apply]
  refine ContDiffOn.div (ContDiffOn.sum fun j _ => ?_) hρ (fun y hy => (hp y hy).ne')
  exact ((hρ.mul (column_smooth hG i j)).fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply
    contDiffOn_const

/-- Divergence with respect to the density ρ of the field f G eᵢ. -/
def divergenceTest (G : Space d → Space d →L[ℝ] Space d) (ρ : Space d → ℝ)
    (i : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ :=
  driftField G ρ x i * f x + ∑ j, G x (dir i) j * partialD j f x

theorem divergenceTest_support (G : Space d → Space d →L[ℝ] Space d) (ρ : Space d → ℝ)
    (i : Fin d) (f : Space d → ℝ) :
    tsupport (divergenceTest G ρ i f) ⊆ tsupport f := by
  refine closure_minimal (support_subset_iff'.mpr ?_) (isClosed_tsupport _)
  intro x hx
  have hd (j : Fin d) : partialD j f x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (fun h => tsupport_fderiv_apply_subset ℝ (dir j) h) hx)
  simp [divergenceTest, hd, image_eq_zero_of_notMem_tsupport hx]

theorem divergenceTest_smooth (ho : IsOpen V) (hG : ContDiffOn ℝ ∞ G V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hp : ∀ y ∈ V, 0 < ρ y) (i : Fin d) (φ : Test V) :
    ContDiff ℝ ∞ (divergenceTest G ρ i φ.f) := by
  have hb := contDiffOn_euclidean.mp (driftField_smooth ho hG hρ hp) i
  have hi : ContDiffOn ℝ ∞ (divergenceTest G ρ i φ.f) V :=
    (hb.mul φ.smooth.contDiffOn).add (ContDiffOn.sum fun j _ =>
      (column_smooth hG i j).mul (φ.der j).smooth.contDiffOn)
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ V
  · exact hi.contDiffAt (ho.mem_nhds hx)
  have h : x ∉ tsupport (divergenceTest G ρ i φ.f) :=
    mt (fun h => φ.inside (divergenceTest_support G ρ i φ.f h)) hx
  refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

/-- The divergence of a column times a test, as a test on the same open set. -/
def divergenceTestImage (ho : IsOpen V) (hG : ContDiffOn ℝ ∞ G V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hp : ∀ y ∈ V, 0 < ρ y) (i : Fin d) (φ : Test V) :
    Test V where
  f := divergenceTest G ρ i φ.f
  smooth := divergenceTest_smooth ho hG hρ hp i φ
  compact := φ.compact.of_isClosed_subset (isClosed_tsupport _) (divergenceTest_support G ρ i φ.f)
  inside := (divergenceTest_support G ρ i φ.f).trans φ.inside

/-- Symmetry converts the coefficient convention of the local expression
to the column convention of the weak gradient. -/
theorem expression_eq_divergence (ρ : Space d → ℝ)
    (hs : ∀ u v, ⟪G x u,v⟫ = ⟪u,G x v⟫) (f : Space d → ℝ) :
    expression G (driftField G ρ) f x =
      -(∑ i, divergenceTest G ρ i (partialD i f) x) := by
  have hsym (i j : Fin d) : G x (dir i) j = G x (dir j) i := by
    simpa [dir, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
      using hs (dir i) (dir j)
  have he : (∑ i, ∑ j, G x (dir j) i * partialD j (partialD i f) x) =
      ∑ i, ∑ j, G x (dir i) j * partialD j (partialD i f) x :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]
  unfold expression divergenceTest
  rw [Finset.sum_add_distrib, he]
  ring

end Kirchhoff.Weights.Domains.Chart
