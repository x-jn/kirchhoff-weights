module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

/-!
# Euclidean real tests and the completed test graph

Test definitions, Green identities and density adapted from Kirchhoff/Statement.lean,
Kirchhoff/Domains/Basic.lean, Test/Calculus.lean, Test/Density.lean and Test/Green.lean
by Jianuo Xu, x-jn/kirchhoff-blowup, revision
78f1f4e147152ae08450b23452da69b071dfae82, CC BY 4.0.
https://github.com/x-jn/kirchhoff-blowup/tree/78f1f4e147152ae08450b23452da69b071dfae82
The namespace, imports and scope are adapted for the two gradient forms.
No compactness or spectral basis is required.
-/

noncomputable section

namespace Kirchhoff.Weights.Domains

open MeasureTheory Set
open scoped ContDiff

/-- Real Euclidean space of dimension d with its standard norm and volume. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The i-th unit coordinate vector. -/
def dir (i : Fin d) : Space d := EuclideanSpace.single i 1

/-- Coordinate derivative via the real Fréchet differential. -/
def partialD (i : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ :=
  fderiv ℝ f x (dir i)

/-- Negative sum of the second coordinate derivatives in the open set. -/
def negLap (f : Space d → ℝ) (x : Space d) : ℝ :=
  -∑ i, partialD i (partialD i f) x

/-- Lebesgue volume restricted to Ω. -/
abbrev μ (Ω : Set (Space d)) : Measure (Space d) := volume.restrict Ω
/-- Real L² for the restricted Lebesgue measure. -/
abbrev H (Ω : Set (Space d)) := Lp ℝ 2 (μ Ω)
/-- Square-integrable vector fields with the sum-of-squares norm. -/
abbrev Grad (Ω : Set (Space d)) := PiLp 2 (fun _ : Fin d => H Ω)
/-- Hilbert product of the value and gradient spaces. -/
abbrev Pair (Ω : Set (Space d)) := WithLp 2 (H Ω × Grad Ω)

/-- Globally smooth real functions with compact support contained in Ω. -/
structure Test (Ω : Set (Space d)) where
  f : Space d → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ Ω

variable {Ω : Set (Space d)}

namespace Test

/-- A partial derivative, again a test function on Ω. -/
def der (φ : Test Ω) (i : Fin d) : Test Ω where
  f := partialD i φ.f
  smooth := (φ.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  compact := φ.compact.fderiv_apply ℝ (dir i)
  inside := (tsupport_fderiv_apply_subset ℝ (dir i)).trans φ.inside

theorem memLp (φ : Test Ω) : MemLp φ.f 2 (μ Ω) :=
  (φ.smooth.continuous.memLp_of_hasCompactSupport (μ := volume) φ.compact).restrict _

theorem partial_memLp (φ : Test Ω) (i : Fin d) : MemLp (partialD i φ.f) 2 (μ Ω) :=
  (φ.der i).memLp

/-- The class of the test function in real L². -/
def val (φ : Test Ω) : H Ω := φ.memLp.toLp φ.f

/-- The L² vector of its coordinate derivatives. -/
def grad (φ : Test Ω) : Grad Ω := WithLp.toLp 2 (fun i => (φ.der i).val)

/-- The test function and its gradient, viewed in the graph norm. -/
def pair (φ : Test Ω) : Pair Ω := WithLp.toLp 2 (φ.val, φ.grad)

/-- Pointwise sum of two tests. -/
def plus (φ ψ : Test Ω) : Test Ω where
  f := φ.f + ψ.f
  smooth := φ.smooth.add ψ.smooth
  compact := φ.compact.add ψ.compact
  inside := (tsupport_add _ _).trans (union_subset φ.inside ψ.inside)

/-- Scalar multiple of a test. -/
def scale (a : ℝ) (φ : Test Ω) : Test Ω where
  f := a • φ.f
  smooth := contDiff_const.smul φ.smooth
  compact := φ.compact.smul_left (f := fun _ => a)
  inside := (tsupport_smul_subset_right (fun _ => a) φ.f).trans φ.inside

theorem pair_plus (φ ψ : Test Ω) : (φ.plus ψ).pair = φ.pair + ψ.pair := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (φ.memLp.toLp_add ψ.memLp) (PiLp.ext fun i => ?_)
  refine Eq.trans (b := ((φ.partial_memLp i).add (ψ.partial_memLp i)).toLp _)
    (MemLp.toLp_congr ((φ.plus ψ).partial_memLp i) _ ?_)
    ((φ.partial_memLp i).toLp_add (ψ.partial_memLp i))
  filter_upwards with x
  simp only [partialD, plus, fderiv_add (φ.smooth.differentiable (by simp) x)
    (ψ.smooth.differentiable (by simp) x), Pi.add_apply]
  rfl

theorem pair_scale (a : ℝ) (φ : Test Ω) : (φ.scale a).pair = a • φ.pair := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (φ.memLp.toLp_const_smul a) (PiLp.ext fun i => ?_)
  refine Eq.trans (b := ((φ.partial_memLp i).const_smul a).toLp _)
    (MemLp.toLp_congr ((φ.scale a).partial_memLp i) _ ?_)
    ((φ.partial_memLp i).toLp_const_smul a)
  filter_upwards with x
  simp only [partialD, scale, fderiv_const_smul (φ.smooth.differentiable (by simp) x),
    Pi.smul_apply]
  rfl

end Test

/-- The graph of the gradient before completion. -/
def testGraph (Ω : Set (Space d)) : Submodule ℝ (Pair Ω) where
  carrier := range (Test.pair (Ω := Ω))
  zero_mem' := by
    let φ : Test Ω := ⟨0, contDiff_const, HasCompactSupport.zero, by simp⟩
    exact ⟨φ.scale 0, by rw [Test.pair_scale, zero_smul]⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨φ.plus ψ, φ.pair_plus ψ⟩
  smul_mem' := by
    rintro a _ ⟨φ, rfl⟩
    exact ⟨φ.scale a, φ.pair_scale a⟩

/-- The Sobolev space with zero trace, with its full graph norm. -/
abbrev V (Ω : Set (Space d)) := ↥(testGraph Ω).topologicalClosure

namespace V

/-- Projection of a completed graph element onto its L² value. -/
def proj (Ω : Set (Space d)) : V Ω →L[ℝ] H Ω :=
  (WithLp.fstL 2 ℝ _ _).comp (testGraph Ω).topologicalClosure.subtypeL

/-- Projection onto its weak gradient. -/
def gradient (Ω : Set (Space d)) : V Ω →L[ℝ] Grad Ω :=
  (WithLp.sndL 2 ℝ _ _).comp (testGraph Ω).topologicalClosure.subtypeL

/-- The L² representative class of a Sobolev element. -/
def val (u : V Ω) := proj Ω u
/-- The weak gradient of a Sobolev element. -/
def grad (u : V Ω) := gradient Ω u
/-- The bilinear Dirichlet form, integrating the inner product of gradients. -/
def energy (u v : V Ω) := inner ℝ (grad u) (grad v)

end V

variable {Ω : Set (Space d)}

namespace Test

theorem val_ae (φ : Test Ω) : (φ.val : Space d → ℝ) =ᵐ[μ Ω] φ.f := φ.memLp.coeFn_toLp

theorem grad_ae (φ : Test Ω) (i : Fin d) :
    (φ.grad i : Space d → ℝ) =ᵐ[μ Ω] partialD i φ.f := (φ.der i).val_ae

end Test

namespace V

def mass (u v : V Ω) := inner ℝ (val u) (val v)
theorem inner_eq (u v : V Ω) : inner ℝ u v = mass u v + energy u v := rfl

end V

def Test.toV (φ : Test Ω) : V Ω := ⟨φ.pair, (testGraph Ω).le_topologicalClosure ⟨φ, rfl⟩⟩

@[simp] theorem Test.val_toV (φ : Test Ω) : V.val φ.toV = φ.val := rfl

@[simp] theorem Test.grad_toV (φ : Test Ω) : V.grad φ.toV = φ.grad := rfl

theorem Test.denseRange_toV (Ω : Set (Space d)) : DenseRange (Test.toV (Ω := Ω)) := by
  intro x
  rw [closure_subtype]
  change (x : Pair Ω) ∈ closure (Subtype.val '' range (Test.toV (Ω := Ω)))
  rw [← Set.range_comp]
  exact x.property

end Kirchhoff.Weights.Domains

namespace Kirchhoff.Weights.Domains

open MeasureTheory Set Filter Function
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {Ω : Set (Space d)}

/-- Integrate against the specified representative of a test. -/
theorem Test.inner_val (φ : Test Ω) (u : H Ω) :
    ⟪u, φ.val⟫ = ∫ x, φ.f x * u x ∂μ Ω := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.val_ae] with x hx
  simp only [RCLike.inner_apply, hx, conj_trivial]

namespace Test

/-- A test may be integrated over the ambient Euclidean space without
introducing a boundary term. -/
theorem inner_test (φ ψ : Test Ω) :
    ⟪φ.val, ψ.val⟫ = ∫ x, ψ.f x * φ.f x := by
  rw [ψ.inner_val]
  refine (integral_congr_ae (μ := μ Ω) (g := fun x => ψ.f x * φ.f x) ?_).trans ?_
  · filter_upwards [φ.val_ae] with x hx
    rw [hx]
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@ψ.inside x) hx), zero_mul]

theorem by_parts (φ ψ : Test Ω) (i : Fin d) :
    ⟪(φ.der i).val, ψ.val⟫ = -⟪φ.val, (ψ.der i).val⟫ := by
  rw [inner_test, inner_test]
  have L (f g : Test Ω) : Integrable (fun x => f.f x * g.f x) :=
    (f.smooth.continuous.mul g.smooth.continuous).integrable_of_hasCompactSupport
      (f.compact.mul_right (f' := g.f))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := ψ.f) (g := φ.f) (v := dir i)
    (L (ψ.der i) φ) (L ψ (φ.der i)) (L ψ φ)
    (fun x _ => ψ.smooth.differentiable (by simp) x)
    (fun x _ => φ.smooth.differentiable (by simp) x)

theorem tsupport_negLap_subset (φ : Test Ω) : tsupport (negLap φ.f) ⊆ tsupport φ.f := by
  refine closure_minimal (support_subset_iff'.mpr ?_) (isClosed_tsupport _)
  intro x hx
  have hz (i : Fin d) : partialD i (partialD i φ.f) x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (fun h => tsupport_fderiv_apply_subset ℝ (dir i)
      (tsupport_fderiv_apply_subset ℝ (dir i) h)) hx)
  simp only [negLap, hz, Finset.sum_const_zero, neg_zero]

/-- The test obtained by applying the positive Laplacian. -/
def laplacian (φ : Test Ω) : Test Ω where
  f := negLap φ.f
  smooth := (ContDiff.sum (s := Finset.univ)
    (f := fun i => partialD i (partialD i φ.f))
    (fun i _ => ((φ.der i).der i).smooth)).neg
  compact := φ.compact.of_isClosed_subset (isClosed_tsupport _) φ.tsupport_negLap_subset
  inside := φ.tsupport_negLap_subset.trans φ.inside

theorem laplacian_val (φ : Test Ω) :
    φ.laplacian.val = -(∑ i, ((φ.der i).der i).val) := by
  apply Lp.ext
  have ha : ∀ᵐ x ∂μ Ω, ∀ i, ((φ.der i).der i).val x = partialD i (partialD i φ.f) x :=
    ae_all_iff.mpr (fun i => ((φ.der i).der i).val_ae)
  filter_upwards [φ.laplacian.val_ae, Lp.coeFn_neg (∑ i, ((φ.der i).der i).val),
    Lp.coeFn_finsetSum Finset.univ (fun i => ((φ.der i).der i).val), ha] with x hx hn hs h
  rw [hx, hn, Pi.neg_apply, hs, Finset.sum_apply]
  simp only [h]
  rfl

end Test

end Kirchhoff.Weights.Domains

namespace Kirchhoff.Weights.Domains

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

/-- An element of the restricted Lebesgue space is determined by its action on
smooth functions supported compactly in the open set. -/
theorem eq_zero_of_inner_test (hΩ : IsOpen Ω) {u : H Ω}
    (hu : ∀ φ : Test Ω, ⟪u, φ.val⟫ = 0) : u = 0 := by
  have hu' := ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hu' (by
    intro g hg hc hi
    let φ : Test Ω := ⟨g, hg, hc, hi⟩
    exact (φ.inner_val u).symm.trans (hu φ))
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (μ Ω)).symm
  filter_upwards [hz, ae_restrict_mem (μ := volume) hΩ.measurableSet] with x hx hmem
  exact hx hmem

/-- The projection of the Dirichlet form domain has dense image in real
Lebesgue space, since its image contains the tests. -/
theorem V.dense_proj (hΩ : IsOpen Ω) : DenseRange (V.proj Ω) := by
  let W := (V.proj Ω).toLinearMap.range
  have hz : Wᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun u hu => eq_zero_of_inner_test hΩ (fun φ => ?_)
    exact (W.mem_orthogonal' u).mp hu φ.val ⟨φ.toV, φ.val_toV⟩
  change Dense (W : Set (H Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, hz, Submodule.bot_orthogonal_eq_top]

/-- Real compactly supported smooth tests on the open set are dense in its
Lebesgue space. -/
theorem Test.denseRange_val (hΩ : IsOpen Ω) : DenseRange (Test.val (Ω := Ω)) :=
  (V.dense_proj hΩ).comp (Test.denseRange_toV Ω) (V.proj Ω).continuous

end Kirchhoff.Weights.Domains

namespace Kirchhoff.Weights.Domains

open Function
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

namespace V

/-- Each coordinate of the closed gradient is the distributional derivative
of the value projection. -/
theorem weak (u : V Ω) (φ : Test Ω) (i : Fin d) :
    ⟪V.grad u i, φ.val⟫ = -⟪V.val u, (φ.der i).val⟫ := by
  refine (Test.denseRange_toV Ω).induction_on
    (p := fun w => ⟪V.grad w i, φ.val⟫ = -⟪V.val w, (φ.der i).val⟫) u ?_ ?_
  · apply isClosed_eq
    · exact ((PiLp.continuous_apply _ _ i).comp (V.gradient Ω).continuous).inner
        continuous_const
    · exact ((V.proj Ω).continuous.inner continuous_const).neg
  · exact fun ψ => ψ.by_parts φ i

/-- Two elements of the Dirichlet graph with equal values have equal gradients.
This identifies the graph with a subspace of the scalar Lebesgue space. -/
theorem injective_proj (hΩ : IsOpen Ω) : Injective (V.proj Ω) := by
  intro u v huv
  change V.val u = V.val v at huv
  have hg : V.grad u = V.grad v := by
    apply PiLp.ext
    intro i
    apply sub_eq_zero.mp
    apply eq_zero_of_inner_test hΩ
    intro φ
    rw [inner_sub_left, weak, weak, huv, sub_self]
  exact Subtype.ext ((WithLp.ext_iff 2).mpr (Prod.ext huv hg))

/-- On compactly supported tests, the operator associated with the form
acts by the negative ordinary Laplacian. -/
theorem energy_test (u : V Ω) (φ : Test Ω) :
    V.energy u φ.toV = ⟪V.val u, φ.laplacian.val⟫ := by
  rw [V.energy, φ.grad_toV, PiLp.inner_apply, φ.laplacian_val, inner_neg_right, inner_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => weak u (φ.der i) i

end V

end Kirchhoff.Weights.Domains
