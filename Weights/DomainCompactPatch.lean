module

public import Weights.DomainManifoldTest
public import Weights.DomainCometric
public import Weights.DomainLocalCutoff

/-!
# Finite localization of compact smooth functions

A succession of chart cutoffs equal to one on a finite cover
decomposes a compactly supported function into actual chart tests.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace


variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]

theorem exists_unit_test (i : M) :
    ∃ χ : Test (coords d i).target, extend (coords d i) χ.f =ᶠ[𝓝 i] (fun _ => (1:ℝ)) := by
  have hi : i ∈ (coords d i).source := mem_chart_source _ _
  obtain ⟨χ,hχ⟩ := exists_local_test (coords d i).open_target
    (contDiffOn_const (c := (1:ℝ))) ((coords d i).map_source hi)
  refine ⟨χ,?_⟩
  filter_upwards [(coords d i).open_source.mem_nhds hi,
    ((coords d i).continuousAt hi).eventually hχ] with p hp he
  exact (extend_apply _ hp _).trans he

variable [IsManifold 𝓘(ℝ, Space d) ∞ M]

theorem localize_test (i : M) (χ : Test (coords d i).target) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F) :
    ∃ φ : Test (coords d i).target, extend (coords d i) φ.f = extend (coords d i) χ.f * F := by
  refine ⟨⟨χ.f * inCoords d i F, mul_contDiffOn (coords d i).open_target χ.smooth
    (smooth_inCoords hF i) χ.inside, χ.compact.mul_right, tsupport_mul_subset_left.trans χ.inside⟩,
    ?_⟩
  ext p
  by_cases hp : p ∈ (coords d i).source
  · simp only [Pi.mul_apply, extend_apply _ hp, inCoords, comp_apply, (coords d i).left_inv hp]
  · rw [Pi.mul_apply,extend_zero _ hp,extend_zero _ hp,zero_mul]

variable [T2Space M]

theorem compact_test_induction (P : (M → ℝ) → Prop)
    (hzero : P 0) (hadd : ∀ f g, P f → P g → P (f+g))
    (htest : ∀ i, ∀ φ : Test (coords d i).target, P (extend (coords d i) φ.f))
    {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (hc : HasCompactSupport F) : P F := by
  classical
  choose χ hχ using (exists_unit_test (d := d) (M := M))
  let Ψ (i : M) := extend (coords d i) (χ i).f
  let W (i : M) := interior {p | Ψ i p = 1}
  have hw (i : M) : i ∈ W i := mem_interior_iff_mem_nhds.mpr (hχ i)
  obtain ⟨t,ht⟩ := (show IsCompact (tsupport F) from hc).elim_finite_subcover W
    (fun _ => isOpen_interior) (fun p _ => mem_iUnion.mpr ⟨p,hw p⟩)
  clear hc
  induction t using Finset.induction generalizing F with
  | empty =>
    have h0 : F = 0 := by
      ext p
      apply image_eq_zero_of_notMem_tsupport
      intro hp
      simpa using ht hp
    rwa [h0]
  | @insert i t _ ih =>
    obtain ⟨φ,hφ⟩ := localize_test i (χ i) hF
    let G := ((1 : M → ℝ) - Ψ i) * F
    have hs : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ G := by
      have hΨ := smooth_extend (coords d i) contMDiffOn_chart (χ i)
      exact smooth_iff_inCoords.mpr (fun j =>
        ((contDiffOn_const (c := (1:ℝ))).sub (smooth_inCoords hΨ j)).mul (smooth_inCoords hF j))
    have ht' : tsupport G ⊆ ⋃ j ∈ t, W j := by
      intro p hp
      obtain ⟨j,hj,hp'⟩ := mem_iUnion₂.mp (ht (tsupport_mul_subset_right hp))
      rcases Finset.mem_insert.mp hj with h|h
      · subst j
        exfalso
        refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hp
        filter_upwards [mem_interior_iff_mem_nhds.mp hp'] with q hq
        change (1 - Ψ i q) * F q = 0
        rw [show Ψ i q = 1 from hq,sub_self,zero_mul]
      · exact mem_iUnion₂.mpr ⟨j,h,hp'⟩
    have hsum : extend (coords d i) φ.f + G = F := by
      rw [hφ]
      change Ψ i * F + ((1 : M → ℝ) - Ψ i) * F = F
      rw [← add_mul, add_sub_cancel,one_mul]
    exact (congrArg P hsum).mp (hadd _ _ (htest i φ) (ih hs ht'))

end Kirchhoff.Weights.Domains.Chart
