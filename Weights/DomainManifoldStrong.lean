module

public import Weights.DomainManifoldOutcome
public import Weights.DomainManifoldCompact

@[expose] public section

/-!
# Recovering the strong equation from its pointwise manifold statement
-/

noncomputable section

namespace Kirchhoff.Weights

open MeasureTheory Filter Function Set Topology Damping
open scoped ContDiff Manifold RealInnerProductSpace

theorem SmoothSpectralCurve.graph_tower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →ₗ.[ℝ] E}
    {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A} {J : Set ℝ} {P : ℝ → E}
    (h : SmoothSpectralCurve hA hn J P) :
    ∃ X : ℕ → ℝ → E, X 0 = P ∧ Domains.Chart.Tower A J X := by
  obtain ⟨s,_,_,U,hU⟩ := Spectral.representation_grid hA (Spectral.nonnegative_iff.mpr hn)
  have hu : Spectral.SmoothPowers U (Spectral.grid s) J P := by
    refine ⟨h.1,fun q hq => ?_⟩
    obtain ⟨X,hX,h'⟩ := h.2 q hq
    exact ⟨X,hX,fun t ht => (hasSpectralPower_iff_model hA hn hU _ _ _).mp (h' t ht)⟩
  exact hu.graph_tower hU

theorem IntrinsicOutcome.zero_damping {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →ₗ.[ℝ] E}
    {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A} {P Q D : ℝ → E}
    {φ : ℝ → ℝ} {T ε : ℝ}
    (h : IntrinsicOutcome hA hn (fun _ => 0) φ ε T P Q D) :
    ∀ t ∈ Ico 0 T, D t = 0 := by
  intro t ht
  have hv := h.2.2.2.2.2.2.2.1 t ht
  exact hv.unique ⟨0,Lp.coeFn_zero _ _ _,map_zero _⟩

namespace Domains.Chart.Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  {g : Cometric d M}
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} [IsFiniteMeasureOnCompacts ν]

  {b : Boundary} {J : Set ℝ} {P Q Z D : ℝ → Lp ℝ 2 ν} {F V B W : ℝ × M → ℝ}

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsFiniteMeasureOnCompacts ν]
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M] in
theorem spatial_slice
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) 𝓘(ℝ, ℝ) ∞ F (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) :
    ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ (fun x => F (t,x)) := by
  have hm : ContMDiff 𝓘(ℝ, Space d) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) ∞
      (fun x : M => (t,x)) := contMDiff_const.prodMk contMDiff_id
  exact contMDiffOn_univ.mp (h.comp hm.contMDiffOn (fun _ _ => ⟨ht,mem_univ _⟩))

/-- The ordinary Laplacian is the graph value as an actual L² function.
The differential equation therefore holds also in the ambient Hilbert space. -/
theorem PointwiseKirchhoff.strong (hν : g.IsVolume ν)
    (h : g.PointwiseKirchhoff ν J P Q Z D F V B W)
    (hs : SmoothSpectralCurve (laplacian_selfAdjoint hν b) (laplacian_nonnegative hν b) J P) :
    ∃ Y : ℝ → Lp ℝ 2 ν, ContDiffOn ℝ ∞ Y J ∧ ∀ t ∈ J,
      (P t,Y t) ∈ (g.laplacian ν b).graph ∧
      g.positiveLap (fun z => F (t,z)) =ᵐ[ν] Y t ∧
      Z t + (2:ℝ) • D t + (1 + ⟪Y t,P t⟫) • Y t = 0 := by
  obtain ⟨X,rfl,hX⟩ := hs.graph_tower
  obtain ⟨L⟩ := laplacian_regularizer hν b
  refine ⟨X 1,hX.2 1,fun t ht => ?_⟩
  obtain ⟨hf,_,hz,hd,_,_,he⟩ := h.2.2.2.2 t ht
  have hF := spatial_slice h.1 ht
  let f := fun z => F (t,z)
  let H := fun z => L.trajectory (fun j => X (j+1)) (t,z)
  have hH : Continuous H := (L.trajectory_space hX.shift ht).continuous
  have hy : H =ᵐ[ν] X 1 t := L.trajectory_ae hX.shift ht
  have hg : (X 0 t,X 1 t) ∈ (g.laplacian ν b).graph := hX.1 0 t ht
  have hl : g.positiveLap f = H := by
    ext p
    have hp : p ∈ (coords d p).source := mem_chart_source _ _
    rw [positiveLap]
    have hl := laplacian_pointwise hν hg hF hH hf hy p ((coords d p).map_source hp)
    rw [(coords d p).left_inv hp] at hl
    exact hl
  have hs' := (laplacian_strain hν hg hF hf).2
  refine ⟨hg,hl.symm ▸ hy,?_⟩
  let c := 1 + ⟪X 1 t,X 0 t⟫
  apply Lp.ext
  filter_upwards [hz,hd,hy,Lp.coeFn_add (Z t + (2:ℝ) • D t) (c • X 1 t),
    Lp.coeFn_add (Z t) ((2:ℝ) • D t),Lp.coeFn_smul (2:ℝ) (D t),
    Lp.coeFn_smul c (X 1 t),Lp.coeFn_zero ℝ 2 ν] with p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hp : p ∈ (coords d p).source := mem_chart_source _ _
  have he' := he p _ ((coords d p).map_source hp)
  rw [(coords d p).left_inv hp,← hs'] at he'
  rw [← hl] at h₃
  change (Z t + (2:ℝ) • D t + c • X 1 t : Lp ℝ 2 ν) p = (0 : Lp ℝ 2 ν) p
  rw [h₄,h₈,Pi.add_apply,h₅,h₇,Pi.add_apply,h₆,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,← h₁,← h₂,← h₃]
  exact he'

omit [T2Space M] [IsFiniteMeasureOnCompacts ν] [IsManifold 𝓘(ℝ, Space d) ∞ M] in
theorem PointwiseKirchhoff.undamped (hν : g.IsVolume ν)
    (h : g.PointwiseKirchhoff ν J P Q Z D F V B W)
    (hD : ∀ t ∈ J, D t = 0) {t : ℝ} (ht : t ∈ J) (p : M) :
    W (t,p) = 0 ∧
    B (t,p) + (1 + ∫ y, ‖g.grad (fun z => F (t,z)) y‖ ^ 2 ∂ν) *
      g.positiveLap (fun z => F (t,z)) p = 0 := by
  have := hν.regular.1
  obtain ⟨_,_,_,hw,_,_,he⟩ := h.2.2.2.2 t ht
  rw [hD t ht] at hw
  have hz : W (t,p) = 0 := congrFun
    (Measure.eq_of_ae_eq (hw.trans (Lp.coeFn_zero _ _ _))
      (spatial_slice h.2.2.2.1 ht).continuous continuous_const) p
  have hp : p ∈ (coords d p).source := mem_chart_source _ _
  have he' := he p _ ((coords d p).map_source hp)
  rw [(coords d p).left_inv hp,hz,mul_zero,add_zero] at he'
  exact ⟨hz,he'⟩

end Domains.Chart.Cometric

end Kirchhoff.Weights
