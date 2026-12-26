module

public import Weights.DomainCyclic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The graph of a real spectral multiplier

An unbounded multiplier acts exactly when it has an L² representative
for the individual vector measure. For symbols regularized by continuous
functions we identify the complete graph with a bounded equation. This
gives closedness without a discreteness assumption on the spectrum.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.IsUnitOperator

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {T : E →L[ℝ] E}

/-- The actual value of the spectral multiplier f at x. -/
def HasValue (h : IsUnitOperator T) (f : I → ℝ) (x z : E) : Prop :=
  ∃ v : Lp ℝ 2 (h.scalarMeasure x), v =ᵐ[h.scalarMeasure x] f ∧ h.cyclic x v = z

variable {h : IsUnitOperator T} {x z w : E} {f : I → ℝ}

theorem HasValue.unique (hz : h.HasValue f x z) (hw : h.HasValue f x w) : z = w := by
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨v, hv, rfl⟩ := hw
  exact congrArg (h.cyclic x) (Lp.ext (hu.trans hv.symm))

theorem HasValue.memLp (hz : h.HasValue f x z) : MemLp f 2 (h.scalarMeasure x) := by
  obtain ⟨v, hv, _⟩ := hz
  exact (memLp_congr_ae hv).mp (Lp.memLp v)

theorem exists_hasValue_iff (h : IsUnitOperator T) (x : E) (f : I → ℝ) :
    (∃ z, h.HasValue f x z) ↔ MemLp f 2 (h.scalarMeasure x) :=
  ⟨fun ⟨_, hz⟩ => hz.memLp, fun hf => ⟨_, hf.toLp f, hf.coeFn_toLp, rfl⟩⟩

theorem HasValue.integral_sq (hz : h.HasValue f x z) :
    ∫ t, (f t) ^ 2 ∂h.scalarMeasure x = ‖z‖ ^ 2 := by
  obtain ⟨v, hv, rfl⟩ := hz
  rw [LinearIsometry.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with t ht
  rw [Real.inner_apply, ht, sq]

theorem hasValue_continuous (h : IsUnitOperator T) (x : E) (a : C(I, ℝ)) :
    h.HasValue a x (h.calculus a x) :=
  ⟨ContinuousMap.toLp 2 (h.scalarMeasure x) ℝ a, a.coeFn_toLp _, h.cyclic_continuous x a⟩

theorem ae_ne_zero (h : IsUnitOperator T) (hi : Function.Injective T) (x : E) :
    ∀ᵐ t ∂h.scalarMeasure x, t ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact h.scalarMeasure_zero_atom hi x

theorem calculus_injective (h : IsUnitOperator T) (hi : Function.Injective T)
    {a : C(I, ℝ)} (ha : ∀ t, t ≠ 0 → a t ≠ 0) : Function.Injective (h.calculus a) := by
  suffices ∀ x, h.calculus a x = 0 → x = 0 by
    intro x y he
    exact sub_eq_zero.mp (this (x - y) (by rw [map_sub, he, sub_self]))
  intro x hx
  have hz : ContinuousMap.toLp 2 (h.scalarMeasure x) ℝ a = 0 :=
    (h.cyclic x).injective (by rw [h.cyclic_continuous, hx, map_zero])
  have hy : ContinuousMap.toLp 2 (h.scalarMeasure x) ℝ (ContinuousMap.const I (1 : ℝ)) = 0 := by
    apply Lp.ext
    have hc := a.coeFn_toLp (p := 2) (𝕜 := ℝ) (h.scalarMeasure x)
    rw [hz] at hc
    filter_upwards [h.ae_ne_zero hi x, hc, Lp.coeFn_zero ℝ 2 (h.scalarMeasure x)] with t ht ht' ht''
    exact (ha t ht (ht'.symm.trans ht'')).elim
  have hx' := h.cyclic_one x
  rwa [hy, map_zero, eq_comm] at hx'

/-- Descend the bounded equation to the cyclic space by the adjoint. -/
theorem adjoint_cyclic_equation (h : IsUnitOperator T) {a b : C(I, ℝ)}
    (he : h.calculus a z = h.calculus b x) :
    ScalarL2.cmul (h.scalarMeasure x) a (adjoint (h.cyclic x).toContinuousLinearMap z) =
      ContinuousMap.toLp 2 (h.scalarMeasure x) ℝ b := by
  apply ext_inner_right ℝ
  intro v
  rw [ScalarL2.cmul_symm, adjoint_inner_left]
  change ⟪z, h.cyclic x (ScalarL2.cmul (h.scalarMeasure x) a v)⟫_ℝ = _
  rw [← h.cyclic_cmul, ← h.calculus_symm, he, ← h.cyclic_continuous,
    LinearIsometry.inner_map_map]

/-- Exact continuous regularization of an unbounded real multiplier. -/
theorem hasValue_iff (h : IsUnitOperator T) (hi : Function.Injective T)
    {a b : C(I, ℝ)} (ha : ∀ t, t ≠ 0 → a t ≠ 0)
    (he : ∀ t, t ≠ 0 → a t * f t = b t) (x z : E) :
    h.HasValue f x z ↔ h.calculus a z = h.calculus b x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [h.cyclic_cmul, ← h.cyclic_continuous]
    apply congrArg (h.cyclic x)
    apply Lp.ext
    filter_upwards [h.ae_ne_zero hi x, hu, ScalarL2.cmul_ae a u,
      b.coeFn_toLp (p := 2) (𝕜 := ℝ) (h.scalarMeasure x)] with t ht hf h1 h2
    rw [h1, hf, h2, he t ht]
  · intro hz
    let v := adjoint (h.cyclic x).toContinuousLinearMap z
    have hv : ScalarL2.cmul (h.scalarMeasure x) a v =
        ContinuousMap.toLp 2 (h.scalarMeasure x) ℝ b := h.adjoint_cyclic_equation hz
    refine ⟨v, ?_, ?_⟩
    · have hh := ScalarL2.cmul_ae a v
      rw [hv] at hh
      filter_upwards [h.ae_ne_zero hi x, hh, b.coeFn_toLp (p := 2) (𝕜 := ℝ)
        (h.scalarMeasure x)] with t ht h1 h2
      apply mul_left_cancel₀ (ha t ht)
      rw [he t ht, ← h1, h2]
    · apply h.calculus_injective hi ha
      rw [h.cyclic_cmul, hv, h.cyclic_continuous, hz]

theorem hasValue_closed (h : IsUnitOperator T) (hi : Function.Injective T)
    {a b : C(I, ℝ)} (ha : ∀ t, t ≠ 0 → a t ≠ 0)
    (he : ∀ t, t ≠ 0 → a t * f t = b t) :
    IsClosed {p : E × E | h.HasValue f p.1 p.2} := by
  simp only [h.hasValue_iff hi ha he]
  exact isClosed_eq ((h.calculus a).continuous.comp continuous_snd)
    ((h.calculus b).continuous.comp continuous_fst)

end Kirchhoff.Weights.IsUnitOperator
