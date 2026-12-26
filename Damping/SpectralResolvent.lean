module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A positive resolvent for an unbounded self-adjoint operator

The ambient space can be real or complex, of arbitrary Hilbert dimension.
Use the graph with its inherited maximum norm. The sum of the two coordinates
is expansive there, and the orthogonal complement of its range is zero.
-/
noncomputable section
open Set LinearPMap
open scoped InnerProductSpace

namespace Damping.Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- Positivity is tested on the actual operator domain. -/
def Nonnegative (A : H →ₗ.[𝕜] H) : Prop :=
  ∀ x : A.domain, 0 ≤ RCLike.re (inner 𝕜 (x : H) (A x))

/-- The operator I+A with the domain identified with its graph. -/
def shift (A : H →ₗ.[𝕜] H) : A.graph →L[𝕜] H :=
  (ContinuousLinearMap.fst 𝕜 H H + ContinuousLinearMap.snd 𝕜 H H).comp A.graph.subtypeL

variable {A : H →ₗ.[𝕜] H}

@[simp] theorem shift_apply (z : A.graph) : shift A z = z.val.1 + z.val.2 := rfl

theorem Nonnegative.graph (h : Nonnegative A) {z : H × H} (hz : z ∈ A.graph) :
    0 ≤ RCLike.re (inner 𝕜 z.1 z.2) := by
  obtain ⟨x, rfl⟩ := (A.mem_graph_iff').mp hz
  exact h x

theorem Nonnegative.expansive (h : Nonnegative A) (z : A.graph) :
    ‖z‖ ≤ ‖shift A z‖ := by
  have hsq : ‖shift A z‖^2 = ‖z.val.1‖^2 +
      2 * RCLike.re (inner 𝕜 z.val.1 z.val.2) + ‖z.val.2‖^2 :=
    norm_add_sq (𝕜 := 𝕜) z.val.1 z.val.2
  change ‖z.val‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith only [hsq, h.graph z.property, sq_nonneg ‖z.val.2‖])
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith only [hsq, h.graph z.property, sq_nonneg ‖z.val.1‖])

theorem Nonnegative.shift_antilipschitz (h : Nonnegative A) :
    AntilipschitzWith 1 (shift A) :=
  (shift A).antilipschitz_of_bound (fun z => by simpa using h.expansive z)

variable [CompleteSpace H]

theorem graph_adjoint (hA : IsSelfAdjoint A) : A.graph.adjoint = A.graph := by
  rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hA.dense_domain,
    LinearPMap.isSelfAdjoint_def.mp hA]

/-- Surjectivity follows from graph closedness and the adjoint identity.
No boundedness hypothesis on A is used. -/
theorem shift_bijective (hA : IsSelfAdjoint A) (h : Nonnegative A) :
    Function.Bijective (shift A) := by
  have : CompleteSpace A.graph :=
    (show IsClosed (A.graph : Set (H × H)) from hA.isClosed).completeSpace_coe
  have hc : IsClosed (Set.range (shift A)) :=
    h.shift_antilipschitz.isClosed_range (shift A).uniformContinuous
  have : CompleteSpace (LinearMap.range (shift A).toLinearMap) := hc.completeSpace_coe
  refine ⟨h.shift_antilipschitz.injective, LinearMap.range_eq_top.mp ?_⟩
  rw [← (LinearMap.range (shift A).toLinearMap).orthogonal_orthogonal,
    Submodule.eq_top_iff']
  intro v w hw
  have hpair : (w, -w) ∈ A.graph := by
    rw [← graph_adjoint hA, Submodule.mem_adjoint_iff]
    intro a b hab
    have hsum : inner 𝕜 (a + b) w = 0 := hw _ ⟨⟨(a,b),hab⟩,rfl⟩
    rw [inner_add_left] at hsum
    simpa only [inner_neg_right, sub_neg_eq_add, add_comm] using hsum
  have hz : (⟨(w,-w),hpair⟩ : A.graph) = 0 := by
    apply h.shift_antilipschitz.injective
    rw [_root_.map_zero, shift_apply]
    exact add_neg_cancel w
  have hw₀ : w = 0 := congrArg (fun z : A.graph => z.val.1) hz
  rw [hw₀, inner_zero_left]

variable (hA : IsSelfAdjoint A) (h : Nonnegative A)

/-- The equation z = x + A x, solved with values in the graph. -/
def graphSection : H →ₗ[𝕜] A.graph :=
  (LinearEquiv.ofBijective (shift A).toLinearMap (shift_bijective hA h)).symm.toLinearMap

@[simp] theorem shift_graphSection (z : H) : shift A (graphSection hA h z) = z :=
  (LinearEquiv.ofBijective (shift A).toLinearMap (shift_bijective hA h)).apply_symm_apply z

theorem graphSection_bound (z : H) : ‖(graphSection hA h z).val.1‖ ≤ ‖z‖ := by
  have hb := h.expansive (graphSection hA h z)
  rw [shift_graphSection] at hb
  exact (norm_fst_le (graphSection hA h z).val).trans hb

/-- The bounded resolvent (I+A)⁻¹. -/
def resolvent : H →L[𝕜] H :=
  ((LinearMap.fst 𝕜 H H).comp (A.graph.subtype.comp
    (graphSection hA h))).mkContinuous 1 (fun z => by
      rw [one_mul]
      exact graphSection_bound hA h z)

theorem resolvent_contracts : ‖resolvent hA h‖ ≤ 1 :=
  (resolvent hA h).opNorm_le_bound zero_le_one (fun z => by
    rw [one_mul]
    exact graphSection_bound hA h z)

theorem resolvent_graph (z : H) :
    (resolvent hA h z, z - resolvent hA h z) ∈ A.graph := by
  have he : (graphSection hA h z).val.1 + (graphSection hA h z).val.2 = z :=
    shift_graphSection hA h z
  have h₂ : z - resolvent hA h z = (graphSection hA h z).val.2 :=
    sub_eq_of_eq_add' he.symm
  rw [h₂]
  exact (graphSection hA h z).property

/-- Exact graph recovery, retaining the potentially proper domain of A. -/
theorem mem_graph_iff_resolvent (x y : H) :
    (x,y) ∈ A.graph ↔ resolvent hA h (x+y) = x := by
  constructor
  · intro hx
    have he : graphSection hA h (x+y) = ⟨(x,y),hx⟩ := by
      apply h.shift_antilipschitz.injective
      rw [shift_graphSection]
      rfl
    exact congrArg (fun z : A.graph => z.val.1) he
  · intro hxy
    simpa only [hxy, add_sub_cancel_left] using resolvent_graph hA h (x+y)

theorem resolvent_range :
    LinearMap.range (resolvent hA h).toLinearMap = A.domain := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨v,hv,-⟩ := A.mem_graph_iff.mp (resolvent_graph hA h z)
    change resolvent hA h z ∈ A.domain
    change (v:H) = resolvent hA h z at hv
    rw [← hv]
    exact v.property
  · intro hx
    exact ⟨_,(mem_graph_iff_resolvent hA h x (A ⟨x,hx⟩)).mp (A.mem_graph ⟨x,hx⟩)⟩

theorem resolvent_injective : Function.Injective (resolvent hA h) := by
  intro x y he
  obtain ⟨u, hu, hu'⟩ := A.mem_graph_iff.mp (resolvent_graph hA h x)
  obtain ⟨v, hv, hv'⟩ := A.mem_graph_iff.mp (resolvent_graph hA h y)
  have huv : u = v := Subtype.ext (hu.trans (he.trans hv.symm))
  have hsub : x - resolvent hA h x = y - resolvent hA h y :=
    hu'.symm.trans ((congrArg A huv).trans hv')
  rw [he] at hsub
  exact sub_left_inj.mp hsub

theorem resolvent_positive : (resolvent hA h).IsPositive := by
  refine ⟨?_, ?_⟩
  · intro x y
    have hy := resolvent_graph hA h y
    rw [← graph_adjoint hA, Submodule.mem_adjoint_iff] at hy
    have hxy : inner 𝕜 (x - resolvent hA h x) (resolvent hA h y) =
        inner 𝕜 (resolvent hA h x) (y - resolvent hA h y) :=
      sub_eq_zero.mp (hy _ _ (resolvent_graph hA h x))
    rw [inner_sub_left, inner_sub_right] at hxy
    exact (sub_left_inj.mp hxy).symm
  · intro x
    have hp := h.graph (resolvent_graph hA h x)
    change 0 ≤ RCLike.re (inner 𝕜 (resolvent hA h x) (x - resolvent hA h x)) at hp
    rw [inner_sub_right, _root_.map_sub] at hp
    exact le_trans inner_self_nonneg (sub_nonneg.mp hp)

include hA h in
theorem exists_resolvent :
    ∃ R : H →L[𝕜] H, R.IsPositive ∧ ‖R‖ ≤ 1 ∧ Function.Injective R ∧
      LinearMap.range R.toLinearMap = A.domain ∧
      ∀ x y : H, (x,y) ∈ A.graph ↔ R (x+y) = x :=
  ⟨resolvent hA h, resolvent_positive hA h, resolvent_contracts hA h, resolvent_injective hA h,
    resolvent_range hA h, mem_graph_iff_resolvent hA h⟩

end Damping.Spectral
