module

public import Damping.CyclicQuadrature
public import Damping.CyclicPolynomials
public import Damping.SpectralCyclicDefs

@[expose] public section

/-!
# The cyclic spectral theorem for a positive contraction

For each vector the cyclic subspace is the isometric image of scalar L²
of a finite regular Borel measure on [0,1]. The constant one gives that
vector and the coordinate multiplier gives the restricted operator.
There is no separability, eigenbasis or spectral gap hypothesis.
-/

noncomputable section
open Set Polynomial MeasureTheory
open scoped unitInterval
namespace Damping.Cyclic

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {R : H →L[𝕜] H} {x : H}

/-- Polynomial images lie in every invariant linear subspace containing the generator. -/
theorem orbit_mem (P : Submodule 𝕜 H) (hx : x ∈ P) (hinv : ∀ y ∈ P, R y ∈ P)
    (p : Polynomial 𝕜) : orbit R x p ∈ P := by
  have hp (k : ℕ) : (R.toLinearMap ^ k) x ∈ P := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hinv _ ih
  change aeval R.toLinearMap p x ∈ P
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact P.sum_mem fun k _ => P.smul_mem _ (hp k)

variable [CompleteSpace H]

/-- The map is forced on the dense family of polynomials by the moment identities. -/
theorem exists_isometry (x : H) (hR : R.IsPositive) (hc : ‖R‖ ≤ 1) :
    ∃ (μ : Measure I) (_hfin : IsFiniteMeasure μ) (_hreg : μ.Regular)
      (U : Lp 𝕜 2 μ →ₗᵢ[𝕜] H), ∀ p, U (polyLp 𝕜 μ p) = orbit R x p := by
  obtain ⟨μ, hfin, hreg, hm⟩ := exists_measure x hR hc
  have hd := polyLp_dense 𝕜 μ
  have he (p : Polynomial 𝕜) : ‖orbit R x p‖ = ‖polyLp 𝕜 μ p‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
      (hm p).symm.trans (polyLp_norm_sq 𝕜 μ p).symm
  exact ⟨μ, hfin, hreg, (orbit R x).extendOfIsometry hd he,
    (orbit R x).extendOfIsometry_eq hd he⟩

/-- The range is exactly the norm closure of the polynomial orbit. This is
the entire cyclic subspace even for a continuous scalar measure. -/
theorem cyclic_model (hR : R.IsPositive) (hc : ‖R‖ ≤ 1) (x : H) :
    ∃ (μ : Measure I) (_hfin : IsFiniteMeasure μ) (_hreg : μ.Regular)
      (U : Lp 𝕜 2 μ →ₗᵢ[𝕜] H),
      Set.range U = closure (Set.range (orbit R x)) ∧
      (∀ p, U (polyLp 𝕜 μ p) = orbit R x p) ∧
      (∀ f, R (U f) = U (coordinate 𝕜 μ f)) := by
  obtain ⟨μ, hfin, hreg, U, hU⟩ := exists_isometry x hR hc
  have hd := polyLp_dense 𝕜 μ
  refine ⟨μ, hfin, hreg, U, ?_, hU, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨f, rfl⟩
      apply hd.induction (P := fun g => U g ∈ closure (Set.range (orbit R x)))
      · rintro _ ⟨p, rfl⟩
        exact subset_closure ⟨p, (hU p).symm⟩
      · exact isClosed_closure.preimage U.continuous
    · refine closure_minimal ?_ U.isometry.isClosedEmbedding.isClosed_range
      rintro _ ⟨p, rfl⟩
      exact ⟨polyLp 𝕜 μ p, hU p⟩
  · intro f
    apply hd.induction (P := fun g => R (U g) = U (coordinate 𝕜 μ g))
    · rintro _ ⟨p, rfl⟩
      rw [coordinate_polyLp, hU, hU, orbit_X_mul]
    · exact isClosed_eq (R.continuous.comp U.continuous)
        (U.continuous.comp (coordinate 𝕜 μ).continuous)

/-- A cyclic model, including minimality and a.e. intertwining. -/
theorem cyclicFor (hR : R.IsPositive) (hc : ‖R‖ ≤ 1) (x : H) :
    Spectral.CyclicFor R x := by
  obtain ⟨μ, hfin, hreg, U, hr, hU, hmul⟩ := cyclic_model hR hc x
  refine ⟨μ, hfin, U, ⟨polyLp 𝕜 μ 1, by rw [hU, orbit_one]⟩, ?_, ?_⟩
  · exact fun f => ⟨coordinate 𝕜 μ f, hmul f, coordinate_ae 𝕜 μ f⟩
  · intro P hP hx hinv f
    have hp : Set.range (orbit R x) ⊆ (P : Set H) := by
      rintro _ ⟨p, rfl⟩
      exact orbit_mem P hx hinv p
    apply closure_minimal hp hP
    rw [← hr]
    exact ⟨f, rfl⟩

end Damping.Cyclic
