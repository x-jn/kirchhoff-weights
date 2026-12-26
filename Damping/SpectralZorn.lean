module

public import Damping.SpectralCyclicDefs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Order.Zorn
public import Mathlib.Order.Preorder.PairwiseChain

@[expose] public section

/-!
# Orthogonal assembly of cyclic multiplication models

Maximality is used on a set of vectors of the given Hilbert space. No
separability assumption is made, and the set of summands need not be countable.
-/
noncomputable section

open Set MeasureTheory Submodule
open scoped InnerProductSpace

namespace Damping.Spectral
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H] {R : H →L[𝕜] H}

omit [NormedAddCommGroup H] [CompleteSpace H] in
private theorem maximal_pairwise (r : H → H → Prop) :
    ∃ s : Set H, Maximal (fun s => Set.Pairwise s r) s := by
  apply zorn_subset {s | Set.Pairwise s r}
  intro c hc hchain
  exact ⟨⋃₀ c, hchain.pairwise_sUnion.mpr (fun t ht => hc ht),
    fun t ht => subset_sUnion_of_mem ht⟩

omit [CompleteSpace H] in
/-- The orthogonal complement of any invariant subspace is invariant. -/
theorem invariant_orthogonal (hR : R.IsPositive)
    {P : Submodule 𝕜 H} (hP : ∀ y ∈ P, R y ∈ P) :
    ∀ y ∈ Pᗮ, R y ∈ Pᗮ := by
  intro y hy x hx
  rw [← hR.inner_left_eq_inner_right]
  exact hy _ (hP x hx)

section Family

variable {G : H → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace 𝕜 (G i)] [∀ i, CompleteSpace (G i)]

/-- Maximal orthogonal families of the cyclic models are total. -/
theorem exists_orthogonal_sum (hR : R.IsPositive) (U : ∀ i : H, G i →ₗᵢ[𝕜] H)
    (hU : ∀ i, ∃ f, U i f = i)
    (hinv : ∀ i f, ∃ g, R (U i f) = U i g)
    (hmin : ∀ i, ∀ P : Submodule 𝕜 H, IsClosed (P : Set H) → i ∈ P →
      (∀ y ∈ P, R y ∈ P) → ∀ f, U i f ∈ P) :
    ∃ s : Set H, IsHilbertSum 𝕜 (fun i : s => G i.val) (fun i : s => U i.val) := by
  classical
  let r (i j : H) := ∀ f g, inner 𝕜 (U i f) (U j g) = 0
  obtain ⟨s, hs⟩ := maximal_pairwise r
  refine ⟨s, IsHilbertSum.mk (fun i j hij =>
    hs.1 i.property j.property (fun he => hij (Subtype.ext he))) ?_⟩
  rw [← orthogonal_orthogonal_eq_closure, ← eq_top_iff, orthogonal_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hxn (i : H) (hi : i ∈ s) : r i x := by
    let P := LinearMap.range (U i).toLinearMap
    have hP : ∀ y ∈ P, R y ∈ P := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨g,hg⟩ := hinv i z
      exact ⟨g, hg.symm⟩
    have hxP : x ∈ Pᗮ := by
      intro y hy
      exact hx _ (mem_iSup_of_mem (⟨i,hi⟩ : s) hy)
    intro f g
    exact hmin x Pᗮ P.isClosed_orthogonal hxP (invariant_orthogonal hR hP) g
      _ ⟨f,rfl⟩
  have hin : (insert x s).Pairwise r := by
    refine hs.1.insert (fun i hi _ => ⟨?_, hxn i hi⟩)
    intro f g
    rw [← inner_conj_symm, hxn i hi g f, map_zero]
  have hxs : x ∈ s := hs.2 hin (subset_insert x s) (mem_insert x s)
  obtain ⟨f,hf⟩ := hU x
  exact inner_self_eq_zero.mp (hx x (mem_iSup_of_mem (⟨x,hxs⟩ : s) ⟨f,hf⟩))

end Family

section Components

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace 𝕜 (G i)] {U : ∀ i : ι, G i →ₗᵢ[𝕜] H}

theorem coordinate_inner (hs : IsHilbertSum 𝕜 G U) (x : H) (i : ι) (f : G i) :
    inner 𝕜 (U i f) x = inner 𝕜 f (hs.linearIsometryEquiv x i) := by
  classical
  rw [← hs.linearIsometryEquiv_symm_apply_single f,
    ← hs.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    lp.inner_single_left]

/-- The identity in each summand is inherited by the coordinates of an
arbitrary vector. Testing with one summand at a time avoids any exchange
of an a.e. quantifier and an uncountable family of null sets. -/
theorem coordinate_intertwine (hs : IsHilbertSum 𝕜 G U)
    (hR : R.IsPositive) (hinv : ∀ i f, ∃ g, R (U i f) = U i g)
    (x : H) (i : ι) {z : G i} (hz : R (U i (hs.linearIsometryEquiv x i)) = U i z) :
    hs.linearIsometryEquiv (R x) i = z := by
  apply ext_inner_left 𝕜
  intro f
  obtain ⟨g,hg⟩ := hinv i f
  calc
    _ = inner 𝕜 (U i f) (R x) := (coordinate_inner hs (R x) i f).symm
    _ = inner 𝕜 (U i g) x := by rw [← hR.inner_left_eq_inner_right, hg]
    _ = inner 𝕜 g (hs.linearIsometryEquiv x i) := coordinate_inner hs x i g
    _ = inner 𝕜 (U i g) (U i (hs.linearIsometryEquiv x i)) :=
      ((U i).inner_map_map _ _).symm
    _ = inner 𝕜 (U i f) (U i z) := by rw [← hg, hR.inner_left_eq_inner_right, hz]
    _ = inner 𝕜 f z := (U i).inner_map_map _ _

end Components

/-- An arbitrary family of cyclic multiplication models gives a Hilbert sum
of mutually orthogonal finite-measure models. -/
theorem diagonal_sum (hR : R.IsPositive) (hcyc : ∀ h, CyclicFor R h) :
    ∃ (s : Set H) (μ : s → Measure UnitInterval),
      (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ V : H ≃ₗᵢ[𝕜] lp (fun i => Lp 𝕜 2 (μ i)) 2,
        ∀ x : H, ∀ i : s, ∀ᵐ t ∂μ i, V (R x) i t = (t : ℝ) • V x i t := by
  classical
  unfold CyclicFor at hcyc
  choose μ hμ U hU hsolve hmin using hcyc
  have hinv : ∀ i f, ∃ g, R (U i f) = U i g := by
    intro i f
    obtain ⟨g,hg,-⟩ := hsolve i f
    exact ⟨g,hg⟩
  obtain ⟨s,hs⟩ := exists_orthogonal_sum hR U hU hinv hmin
  refine ⟨s, fun i => μ i.val, fun i => hμ i.val, hs.linearIsometryEquiv, ?_⟩
  intro x i
  obtain ⟨g,hg,hae⟩ := hsolve i.val (hs.linearIsometryEquiv x i)
  rw [coordinate_intertwine hs hR (fun j => hinv j.val) x i hg]
  exact hae

end Damping.Spectral
