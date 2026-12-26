module

public import Weights.DomainManifoldExample
public import Weights.BoundaryRegularModelMoments
public import Unified.JoinOperator

@[expose] public section

/-!
# Blow-up on a smooth Riemannian manifold

The two operators are defined by the closures of the compactly
supported and weak gradient graphs. Both use the Riemannian measure
induced by the tangent metric. The proof uses no completeness assumption
on the metric.
-/

noncomputable section
namespace Kirchhoff.Weights.Domains.Chart.Riemannian

open MeasureTheory Set Damping Bundle
open scoped ContDiff Manifold

universe u

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Space d) M]
  [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Space d) ∞ (Space d)
    (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {γ φ : ℝ → ℝ} {δ σ : ℝ}

variable (d M) in
/-- A single spectral trajectory and its manifold representatives.
The strain uses the gradient in the Riemannian tangent bundle. -/
def CommonManifoldOutcome (b : Boundary) (γ φ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ (T : ℝ) (P Q L D Z : ℝ → Lp ℝ 2 (canonicalVolume d M)) (F V B W : ℝ × M → ℝ),
    Spectral.CommonOutcome (selfAdjoint d M b)
      (Spectral.nonnegative_iff.mpr (nonnegative d M b)) γ φ ε T P Q L D ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt P (Q t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
    (cometric d M).PointwiseKirchhoff (canonicalVolume d M) (Ico 0 T) P Q Z D F V B W ∧
    ∀ t ∈ Ico 0 T, ‖L t‖^2 =
      ∫ y, ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖^2 ∂canonicalVolume d M

theorem common_realization {b : Boundary} {ε : ℝ} (hγ : RegularDamping γ)
    (h : Spectral.OperatorExample (selfAdjoint d M b)
      (Spectral.nonnegative_iff.mpr (nonnegative d M b)) γ φ ε) :
    CommonManifoldOutcome d M b γ φ ε := by
  obtain ⟨T,P,Q,L,D,hc⟩ := h.common hγ
  obtain ⟨_,_,_,_,he,_⟩ := hc.model
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) := (hc.multipliers he.representation ht).2
  obtain ⟨X,Z,rfl,hg,hs,hq,hz,heq⟩ := he.physical_graph hd
  have hν := (cometric d M).isVolume_riemannianVolume
  obtain ⟨F,V,B,W,hp⟩ := Cometric.pointwise_of_graph hν (uniqueDiffOn_Ico 0 T)
    (b := b) (X := X) (w := D) ⟨hg,hs⟩ hq hz heq
  refine ⟨T,X 0,Q,L,D,Z,F,V,B,W,hc,hq,hz,hp,fun t ht => ?_⟩
  have hF := Cometric.spatial_slice hp.1 ht
  have hL := (hc.multipliers he.representation ht).1
  rw [← funext (gradient_norm_sq hF)]
  exact (he.representation.root_norm_sq hL (hg 0 t ht)).trans
    (Cometric.laplacian_strain hν (b := b) (hg 0 t ht) hF ((hp.2.2.2.2 t ht).1)).2

theorem CommonManifoldOutcome.manifold {b : Boundary} {ε : ℝ}
    (h : CommonManifoldOutcome d M b γ φ ε) :
    Cometric.ManifoldOutcome (cometric d M).isVolume_riemannianVolume b γ φ ε := by
  obtain ⟨T,P,Q,L,D,Z,F,V,B,W,hc,hq,hz,hp,_⟩ := h
  exact ⟨T,P,Q,D,Z,F,V,B,W,hc.intrinsic,hq,hz,hp⟩

theorem CommonManifoldOutcome.criterion_lt_top {b : Boundary} {ε : ℝ}
    (h : CommonManifoldOutcome d M b γ φ ε)
    (hγ : RegularDamping γ) (hφ : Weight φ) : Waits.criterion γ φ < ⊤ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc,_⟩ := h
  exact hc.criterion_lt_top hγ hφ

variable [Nonempty M]

private theorem on_manifold_of_operator (hd : 0 < d) (b : Boundary)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    Spectral.OperatorExample (selfAdjoint d M b)
      (Spectral.nonnegative_iff.mpr (nonnegative d M b)) γ φ ε :=
  Damping.Spectral.operator_blowup (selfAdjoint d M b) (Spectral.nonnegative_iff.mpr (nonnegative d M b))
    (relativelyDense M hd b) hγ hφ hfin ε hε

theorem manifold_common (hd : 0 < d) (b : Boundary)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    CommonManifoldOutcome d M b γ φ ε :=
  common_realization hγ (on_manifold_of_operator hd b hγ hφ hfin ε hε)

/-- The integral criterion is necessary and sufficient even when the model,
the realization on the manifold and the loss budget are imposed together. -/
theorem manifold_common_iff (hd : 0 < d) (b : Boundary)
    (hγ : RegularDamping γ) (hφ : Weight φ) (ε : ℝ) (hε : 0 < ε) :
    CommonManifoldOutcome d M b γ φ ε ↔ Waits.criterion γ φ < ⊤ :=
  ⟨fun h => h.criterion_lt_top hγ hφ, fun hf => manifold_common hd b hγ hφ hf ε hε⟩

/-- Full spectral moments for every weight in the convergent regime.
The pointwise and graph equations for these same fields are given by
`physical`, with the actual tangent gradient in the strain integral. -/
theorem manifold_blowup (hd : 0 < d) (b : Boundary)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    Cometric.ManifoldOutcome (cometric d M).isVolume_riemannianVolume b γ φ ε :=
  (manifold_common (M := M) hd b hγ hφ hfin ε hε).manifold

/-- At zero damping the prescribed loss bound can be taken to be zero.
The data use the arbitrary weight appearing in the hypothesis. -/
theorem manifold_undamped_common (hd : 0 < d) (b : Boundary)
    (hφ : IsWeight φ)
    (hfin : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤) :
    CommonManifoldOutcome d M b (fun _ => 0) φ 0 := by
  rw [← Threshold.zero_formula] at hfin
  exact common_realization Threshold.zero_regular (on_manifold_of_operator hd b
    Threshold.zero_regular (Threshold.weight_iff.mpr hφ) hfin 1 one_pos).zero_loss

theorem manifold_common_zero_iff (hd : 0 < d) (b : Boundary) (hφ : IsWeight φ) :
    CommonManifoldOutcome d M b (fun _ => 0) φ 0 ↔
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤ := by
  constructor
  · intro h
    rw [← Threshold.zero_formula]
    exact h.criterion_lt_top Threshold.zero_regular (Threshold.weight_iff.mpr hφ)
  exact manifold_undamped_common hd b hφ

theorem manifold_undamped (hd : 0 < d) (b : Boundary)
    (hφ : IsWeight φ)
    (hfin : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤) :
    Cometric.ManifoldOutcome (cometric d M).isVolume_riemannianVolume b (fun _ => 0) φ 0 :=
  (manifold_undamped_common (M := M) hd b hφ hfin).manifold

theorem manifold_power_common (hd : 0 < d) (b : Boundary)
    (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (ε : ℝ) (hε : 0 < ε) :
    CommonManifoldOutcome d M b (Powers.power δ σ)
      (LogWeights.weight (effectiveExponent δ σ)) ε := by
  obtain ⟨hγ,hφ,hc⟩ := power_log_parameters hδ hσ hlt
  exact manifold_common hd b hγ hφ
    ((Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mp hc) ε hε

/-- One pair of initial vectors simultaneously has all the exponential
domains above the threshold. The threshold is one at zero damping. -/
theorem manifold_power (hd : 0 < d) (b : Boundary)
    (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (ε : ℝ) (hε : 0 < ε) :
    Cometric.ManifoldGevreyOutcome (cometric d M).isVolume_riemannianVolume b
      (Powers.power δ σ) (LogWeights.weight (effectiveExponent δ σ)) ε
      (if δ = 0 then 1 else 1 / (1 - 2 * σ)) := by
  obtain ⟨T,P,Q,L,D,Z,F,V,B,W,hc,hq,hz,hp,_⟩ :=
    manifold_power_common (M := M) hd b hδ hσ hlt ε hε
  exact ⟨T,P,Q,D,Z,F,V,B,W,hc.intrinsic,hc.intrinsic.power_gevrey hlt,hq,hz,hp⟩

theorem manifold_gevrey_undamped_common (hd : 0 < d) (b : Boundary) :
    CommonManifoldOutcome d M b
      (fun _ => 0) (LogWeights.weight 0) 0 := by
  have hp := power_log_parameters (δ := 0) (σ := 0) le_rfl le_rfl (by norm_num)
  have h0 : Powers.power 0 0 = fun _ => 0 := by
    funext x
    simp [Powers.power]
  rw [h0,effectiveExponent_zero] at hp
  obtain ⟨hγ,hφ,hc⟩ := hp
  have hf := (Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mp hc
  change Threshold.integral (fun _ => 0) (LogWeights.weight 0) < ⊤ at hf
  rw [Threshold.zero_formula] at hf
  exact manifold_undamped_common hd b (Threshold.weight_iff.mp hφ) hf

/-- The undamped realization, with zero loss, a common pair for every
Gevrey order above one and every positive radius. -/
theorem manifold_gevrey_undamped (hd : 0 < d) (b : Boundary) :
    Cometric.ManifoldGevreyOutcome (cometric d M).isVolume_riemannianVolume b
      (fun _ => 0) (LogWeights.weight 0) 0 1 :=
  (manifold_gevrey_undamped_common (M := M) hd b).manifold.gevrey_undamped

end Kirchhoff.Weights.Domains.Chart.Riemannian
