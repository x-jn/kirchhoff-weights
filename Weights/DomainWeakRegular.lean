module

public import Weights.DomainWeakChart

/-!
# Identification of the weak gradient on smooth representatives
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  {g : Cometric d M}
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} [IsFiniteMeasureOnCompacts ν]
  {F : M → ℝ} {u : Lp ℝ 2 ν} {v : Fields d ν}

theorem Weak.integrals (hv : g.Weak ν u v) (hν : g.IsVolume ν)
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (hu : F =ᵐ[ν] u) (i : M) (j : Fin d) (φ : Test (coords d i).target) :
    (∫ y, φ.f y * (⟪g.frame i y (dir j),v ((coords d i).symm y)⟫ -
      g.component i j F y) ∂chartMeasure (coords d i) ν) = 0 := by
  have h₁ : Integrable (fun y => φ.f y * ⟪g.frame i y (dir j),v ((coords d i).symm y)⟫)
      (chartMeasure (coords d i) ν) := by
    have hf := g.memLp_column ν i j φ
    have hx := memLp_vector_coords (coords d i) ν v
    refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hx.toLp _)).congr ?_
    filter_upwards [hf.coeFn_toLp,hx.coeFn_toLp] with y hy hz
    rw [hy,hz,column,real_inner_smul_left,comp_apply]
  have h₂ : Integrable (fun y => φ.f y * g.component i j F y) (chartMeasure (coords d i) ν) :=
    (chart_by_parts_integrable (coords d i).open_target (g.smooth i) (g.smooth_density i)
      (g.pos_density i) (hν i) (smooth_inCoords hF i) j φ).1
  simp_rw [mul_sub]
  rw [integral_sub h₁ h₂,weak_chart_iff.mp hv i j φ,chart_component hν hF hu i j φ,sub_self]

omit [SecondCountableTopology M] [T2Space M] in
theorem locallyIntegrableOn_component (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (i : M) (j : Fin d) :
    LocallyIntegrableOn (g.component i j F) (coords d i).target (chartMeasure (coords d i) ν) := by
  let e := coords d i
  have hg : ContinuousOn (_root_.gradient (inCoords d i F)) e.target :=
    (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp_continuousOn
      ((smooth_inCoords hF i).fderiv_of_isOpen (m := ∞) e.open_target (by simp)).continuousOn
  have hc : ContinuousOn (g.component i j F) e.target :=
    ((g.smooth i).continuousOn.clm_apply continuousOn_const).inner hg
  rw [locallyIntegrableOn_iff e.open_target.isLocallyClosed]
  intro K hs hk
  have : IsFiniteMeasure ((chartMeasure e ν).restrict K) :=
    isFiniteMeasure_restrict.mpr (chartMeasure_compact_lt_top e ν hk hs).ne
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hc.mono hs)
  have hm : MemLp (g.component i j F) 2 ((chartMeasure e ν).restrict K) :=
    MemLp.of_bound ((hc.mono hs).aestronglyMeasurable_of_isCompact hk hk.measurableSet) C
      ((ae_restrict_mem hk.measurableSet).mono hC)
  exact hm.integrable (by norm_num)

theorem Weak.component_ae (hv : g.Weak ν u v) (hν : g.IsVolume ν)
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F) (hu : F =ᵐ[ν] u) (i : M) (j : Fin d) :
    ∀ᵐ y ∂chartMeasure (coords d i) ν, y ∈ (coords d i).target →
      ⟪g.frame i y (dir j),v ((coords d i).symm y)⟫ = g.component i j F y := by
  let e := coords d i
  have h₁ := locallyIntegrableOn_inner_of_memLp e.open_target
    (fun _ hk hs => chartMeasure_compact_lt_top e ν hk hs)
    (v ∘ e.symm) (memLp_vector_coords e ν v) _ (g.frame_column ν i (dir j))
    (g.frame_norm i continuousOn_const)
  have h₂ := locallyIntegrableOn_component (g := g) (ν := ν) hF i j
  have he := ae_eq_zero_of_integral_test_mul_eq_zero e.open_target (h₁.sub h₂)
    (hv.integrals hν hF hu i j)
  exact he.mono fun _ hy hy' => sub_eq_zero.mp (hy hy')

theorem Weak.grad_ae (hv : g.Weak ν u v) (hν : g.IsVolume ν)
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F) (hu : F =ᵐ[ν] u) :
    g.grad F =ᵐ[ν] v := by
  refine ae_of_local (ν := ν) (W := fun i => (coords d i).source)
    (fun p => (coords d p).open_source.mem_nhds (mem_chart_source _ _)) ?_
  intro i
  filter_upwards [ae_all_iff.mpr (fun j => ae_in_chart (hv.component_ae hν hF hu i j))]
    with p hp hs
  have hy := (coords d i).map_source hs
  apply sub_eq_zero.mp
  apply eq_zero_of_frame_pairing _ (g.frame_surjective i _ hy)
  intro j
  have hh := hp j hs hy
  rw [(coords d i).left_inv hs] at hh
  rw [inner_sub_right,hh,g.grad_at hF i p hs,g.frame_pair i _ hy]
  exact sub_self _

end Cometric

end Kirchhoff.Weights.Domains.Chart
