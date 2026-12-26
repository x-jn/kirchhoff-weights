module

public import Weights.DomainChartTests
public import Weights.DomainRegularizer
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Local and global representatives on a manifold

The input at a fixed time is the graph tower of an unbounded operator.
The local selections are glued by uniqueness on overlaps with respect
to a measure positive on nonempty open subsets.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Topology Function
open scoped ContDiff Manifold RealInnerProductSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M}

omit [BorelSpace M] in
theorem ae_of_local [SecondCountableTopology M] {W : M → Set M}
    (hW : ∀ p, W p ∈ 𝓝 p) {P : M → Prop}
    (hp : ∀ p, ∀ᵐ x ∂ν, x ∈ W p → P x) : ∀ᵐ x ∂ν, P x := by
  obtain ⟨s,hs,hU⟩ := TopologicalSpace.countable_cover_nhds hW
  have := hs.to_subtype
  filter_upwards [ae_all_iff.mpr fun i : s => hp i] with x hx
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (show x ∈ ⋃ i ∈ s, W i by rw [hU]; exact mem_univ _)
  exact hx ⟨i,hi⟩ hx'

variable [ChartedSpace (Space d) M]

def InGraph (A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν) (u : ℕ → Lp ℝ 2 ν) : Prop :=
  ∀ j, (u j, u (j+1)) ∈ A.graph

/-- Representative on a spatial open set, smooth also at endpoints of the
time interval in the sense of smoothness within the product set. -/
structure LocalSmooth (d : ℕ) [ChartedSpace (Space d) M]
    (A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν) (W : Set M) where
  value : (ℕ → Lp ℝ 2 ν) → M → ℝ
  ae : ∀ u, InGraph A u → ∀ᵐ x ∂ν, x ∈ W → value u x = u 0 x
  smooth : ∀ {J : Set ℝ} (u : ℕ → ℝ → Lp ℝ 2 ν),
    (∀ t ∈ J, InGraph A (fun j => u j t)) → (∀ j, ContDiffOn ℝ ∞ (u j) J) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => value (fun j => u j p.1) p.2) (J ×ˢ W)
  deriv : ∀ {J : Set ℝ} {t : ℝ} {u : ℕ → ℝ → Lp ℝ 2 ν} {v : ℕ → Lp ℝ 2 ν},
    (∀ j, HasDerivWithinAt (u j) (v j) J t) → ∀ x : M,
    HasDerivWithinAt (fun s => value (fun j => u j s) x) (value v x) J t

namespace LocalSmooth

variable {A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν}

omit [BorelSpace M] in
theorem continuousOn {W : Set M} (L : LocalSmooth d A W) {u : ℕ → Lp ℝ 2 ν}
    (hu : InGraph A u) : ContinuousOn (L.value u) W := by
  have h := L.smooth (J := univ) (fun j _ => u j) (fun _ _ => hu) (fun _ => contDiffOn_const)
  exact h.continuousOn.comp (s := W) (f := fun x => ((0 : ℝ),x))
    (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨mem_univ _,hx⟩)

theorem equalOn [ν.IsOpenPosMeasure] {U W : Set M} (L : LocalSmooth d A U)
    (K : LocalSmooth d A W) (ho : IsOpen U) (ho' : IsOpen W)
    {u : ℕ → Lp ℝ 2 ν} (hu : InGraph A u) :
    EqOn (L.value u) (K.value u) (U ∩ W) := by
  refine Measure.eqOn_open_of_ae_eq (μ := ν) ?_ (ho.inter ho')
    ((L.continuousOn hu).mono inter_subset_left) ((K.continuousOn hu).mono inter_subset_right)
  refine (ae_restrict_iff' (ho.inter ho').measurableSet).mpr ?_
  filter_upwards [L.ae u hu,K.ae u hu] with x h₁ h₂ hx
  exact (h₁ hx.1).trans (h₂ hx.2).symm

def glue [ν.IsOpenPosMeasure] [SecondCountableTopology M] {W : M → Set M}
    (ho : ∀ p, IsOpen (W p)) (hm : ∀ p, p ∈ W p) (L : ∀ p, LocalSmooth d A (W p)) :
    LocalSmooth d A univ where
  value u x := (L x).value u x
  ae := by
    intro u hu
    refine ae_of_local (ν := ν) (W := W) (fun p => (ho p).mem_nhds (hm p)) ?_
    intro p
    filter_upwards [(L p).ae u hu] with x hx hx' _
    exact ((L x).equalOn (L p) (ho x) (ho p) hu ⟨hm x,hx'⟩).trans (hx hx')
  smooth := by
    intro J u hu hs
    apply contMDiffOn_of_locally_contMDiffOn
    intro p hp
    refine ⟨univ ×ˢ W p.2,isOpen_univ.prod (ho _),⟨mem_univ _,hm _⟩,?_⟩
    apply ((L p.2).smooth u hu hs).congr_mono
    · intro q hq
      exact (L q.2).equalOn (L p.2) (ho _) (ho _) (hu _ hq.1.1) ⟨hm _,hq.2.2⟩
    · exact fun _ h => ⟨h.1.1,h.2.2⟩
  deriv := fun hu x => (L x).deriv hu x

end LocalSmooth

end Kirchhoff.Weights.Domains.Chart
