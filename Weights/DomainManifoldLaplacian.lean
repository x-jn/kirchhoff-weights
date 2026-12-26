module

public import Weights.DomainManifoldCore
public import Weights.DomainManifoldInterior
public import Weights.DomainForms

/-!
# Dirichlet and variational Neumann realizations on a Riemannian manifold

The metric need not be complete. The two choices use the closed graph
forms of the gradient, with or without closure from compact smooth data.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  (g : Cometric d M)
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure M) [IsFiniteMeasureOnCompacts ν]

def laplacian (b : Boundary) : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν :=
  ClosedForm.operator (F := g.Energy ν b) (E := Lp ℝ 2 ν) (g.inclusion ν b)

variable {g ν}

theorem laplacian_graph (hν : g.IsVolume ν) (b : Boundary) (x f : Lp ℝ 2 ν) :
    (x,f) ∈ (g.laplacian ν b).graph ↔
      ∃ u : g.Energy ν b, g.inclusion ν b u = x ∧
        ∀ v : g.Energy ν b, ⟪g.gradient ν b u,g.gradient ν b v⟫ = ⟪f,g.inclusion ν b v⟫ := by
  rw [laplacian,ClosedForm.variational (inclusion_dense hν b)]
  constructor
  · rintro ⟨u,rfl,hu⟩
    refine ⟨u,rfl,fun v => ?_⟩
    have h := hu v
    rw [energy_inner,inner_add_left,add_comm] at h
    exact add_right_cancel h
  · rintro ⟨u,rfl,hu⟩
    exact ⟨u,rfl,fun v => by rw [energy_inner,inner_add_left,hu,add_comm]⟩

theorem laplacian_selfAdjoint (hν : g.IsVolume ν) (b : Boundary) :
    IsSelfAdjoint (g.laplacian ν b) :=
  ClosedForm.selfAdjoint (F := g.Energy ν b) (E := Lp ℝ 2 ν) (inclusion_dense hν b)

theorem laplacian_nonnegative (hν : g.IsVolume ν) (b : Boundary) :
    OperatorNonnegative (g.laplacian ν b) :=
  ClosedForm.nonnegative (F := g.Energy ν b) (E := Lp ℝ 2 ν)
    (inclusion_dense hν b) inclusion_le

theorem laplacian_test (hν : g.IsVolume ν) (b : Boundary) (i : M)
    (φ : Test (coords d i).target) :
    (testVal (coords d i) ν φ,testVal (coords d i) ν (g.lapTest i φ)) ∈
      (g.laplacian ν b).graph := by
  refine (laplacian_graph hν b _ _).mpr ⟨testInEnergy hν b i φ,rfl,fun v => ?_⟩
  rw [real_inner_comm,real_inner_comm (g.inclusion ν b v)]
  exact (gradient_weak v).green i φ

theorem extends_expression (hν : g.IsVolume ν) (b : Boundary) (i : M) :
    ExtendsExpression (g.laplacian ν b) (coords d i) (g.G i) (g.drift i) :=
  fun φ => ⟨_,_,testVal_ae _ ν φ,testVal_ae _ ν (g.lapTest i φ),laplacian_test hν b i φ⟩

theorem local_expression (hν : g.IsVolume ν) (b : Boundary) (i : M) :
    LocalExpression (g.laplacian ν b) (coords d i) :=
  ⟨g.G i,g.drift i,g.ρ i,g.smooth i,g.smooth_drift i,g.symm i,g.pos i,
    (g.smooth_density i).continuousOn,g.pos_density i,hν i,extends_expression hν b i⟩

theorem laplacian_relativelyDense [Nonempty M] (hd : 0 < d) (hν : g.IsVolume ν)
    (b : Boundary) : RelativelyDense (frequencySpectrum (g.laplacian ν b)) := by
  have := hν.regular.1
  obtain ⟨p⟩ := ‹Nonempty M›
  exact (local_expression hν b p).relativelyDense (laplacian_selfAdjoint hν b) hd
    ⟨p,mem_chart_source _ _⟩

theorem laplacian_regularizer (hν : g.IsVolume ν) (b : Boundary) :
    Nonempty (LocalSmooth d (g.laplacian ν b) univ) := by
  have := hν.regular.1
  exact manifold_regularizer (laplacian_selfAdjoint hν b) (local_expression hν b)

theorem laplacian_strain (hν : g.IsVolume ν) {b : Boundary} {x f : Lp ℝ 2 ν}
    (h : (x,f) ∈ (g.laplacian ν b).graph) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F) (he : F =ᵐ[ν] x) :
    Integrable (fun p => ‖g.grad F p‖ ^ 2) ν ∧ ⟪f,x⟫ = ∫ p, ‖g.grad F p‖ ^ 2 ∂ν := by
  obtain ⟨u,rfl,hu⟩ := (laplacian_graph hν b _ _).mp h
  have hv := (gradient_weak u).grad_ae hν hF he
  let v := g.gradient ν b u
  have heq : (fun p => ⟪v p,v p⟫) =ᵐ[ν] (fun p => ‖g.grad F p‖ ^ 2) := by
    filter_upwards [hv] with p hp
    rw [real_inner_self_eq_norm_sq,hp]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) v v).congr heq,
    (hu u).symm.trans ((L2.inner_def _ _).trans (integral_congr_ae heq))⟩

end Cometric

end Kirchhoff.Weights.Domains.Chart
