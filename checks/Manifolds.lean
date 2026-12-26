module

import Solution

noncomputable section
namespace Checks.Manifolds

open Kirchhoff.Weights Kirchhoff.Weights.Domains Kirchhoff.Weights.Domains.Chart
open Kirchhoff.Weights.Domains.Chart.Riemannian
open MeasureTheory Filter Function Set Topology Damping Bundle
open scoped ContDiff Manifold RealInnerProductSpace

universe u

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Space d) M]
  [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Space d) ∞ (Space d)
    (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  {γ φ : ℝ → ℝ} {δ σ : ℝ}

/-- A single time interval, the two initial projections, every spectral
moment and the full left divergence for the same strong trajectory. -/
theorem full_weight (hd : 0 < d) (b : Boundary)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hf : Waits.criterion γ φ < ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : ℝ) (P Q L D Z Y : ℝ → Lp ℝ 2 (canonicalVolume d M))
      (F V B W : ℝ × M → ℝ),
      Spectral.CommonOutcome (selfAdjoint d M b) (Spectral.nonnegative_iff.mpr (nonnegative d M b))
        γ φ ε T P Q L D ∧
      (∃ (s : Set (Lp ℝ 2 (canonicalVolume d M))) (μ : s → Measure Spectral.UnitInterval),
        ∃ U : Lp ℝ 2 (canonicalVolume d M) ≃ₗᵢ[ℝ] Lp ℝ 2 (Damping.DirectSum.measure μ),
          Spectral.Represents (operator d M b) U (Spectral.grid s) ∧
          Local.IsGraphSolution (Damping.DirectSum.measure μ) (Spectral.grid s) (γ ∘ Spectral.grid s)
            (fun r => 1+r) (Ico 0 T) 0 (U (P 0)) (U (Q 0))
            (fun t => U (P t)) (fun t => U (Q t)) ∧
          ¬ ∃ x v, Local.IsGraphSolution (Damping.DirectSum.measure μ) (Spectral.grid s)
            (γ ∘ Spectral.grid s) (fun r => 1+r) (Icc 0 T) 0 (U (P 0)) (U (Q 0)) x v) ∧
      (∀ t ∈ Ico 0 T, ‖L t‖^2 =
        ∫ y, ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖^2 ∂canonicalVolume d M) ∧
      0 < T ∧
      frequencyProjection (selfAdjoint d M b) (nonnegative d M b)
        (show MeasurableSet (Ici (1 : ℝ)) from measurableSet_Ici) (P 0) = P 0 ∧
      frequencyProjection (selfAdjoint d M b) (nonnegative d M b)
        (show MeasurableSet (Ici (1 : ℝ)) from measurableSet_Ici) (Q 0) = Q 0 ∧
      (∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
        (∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (Θ * φ x) * x ^ q)
          ∂(frequencyMeasure (selfAdjoint d M b) (nonnegative d M b) (P 0) +
            frequencyMeasure (selfAdjoint d M b) (nonnegative d M b) (Q 0))) < ⊤) ∧
      SmoothSpectralCurve (selfAdjoint d M b) (nonnegative d M b) (Ico 0 T) P ∧
      SmoothSpectralCurve (selfAdjoint d M b) (nonnegative d M b) (Ico 0 T) Q ∧
      (∀ t ∈ Ico 0 T, HasFrequencyValue (selfAdjoint d M b) (nonnegative d M b)
        γ (Q t) (D t)) ∧
      IntegrableOn (fun t => ⟪D t,Q t⟫) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, ⟪D t,Q t⟫) ≤ ε ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt P (Q t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, (P t,Y t) ∈ (operator d M b).graph ∧
        (cometric d M).positiveLap (fun z => F (t,z)) =ᵐ[canonicalVolume d M] Y t ∧
        Z t + (2:ℝ) • D t + (1 + ⟪Y t,P t⟫) • Y t = 0) ∧
      (cometric d M).PointwiseKirchhoff (canonicalVolume d M) (Ico 0 T) P Q Z D F V B W ∧
      (∀ t ∈ Ico 0 T,
        Integrable (fun y => ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖^2)
          (canonicalVolume d M) ∧
        ∀ p : M, B (t,p) + 2 * W (t,p) +
          (1 + ∫ y, ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖^2 ∂canonicalVolume d M) *
            (cometric d M).positiveLap (fun z => F (t,z)) p = 0) ∧
      (∃ u : ℝ → (cometric d M).Energy (canonicalVolume d M) b, ContDiffOn ℝ ∞ u (Ico 0 T) ∧
        EqOn ((cometric d M).inclusion (canonicalVolume d M) b ∘ u) P (Ico 0 T) ∧
        ∀ x v, ¬ Tendsto (fun t => (u t,Q t)) (𝓝[<] T) (𝓝 (x,v))) ∧
      ∀ α : ℝ, 0 < α → ∃ X R : ℝ → Lp ℝ 2 (canonicalVolume d M),
        (∀ t ∈ Ico 0 T,
          HasSpectralPower (selfAdjoint d M b) (nonnegative d M b) (1/2+α) (P t) (X t) ∧
          HasSpectralPower (selfAdjoint d M b) (nonnegative d M b) α (Q t) (R t)) ∧
        Tendsto (fun t => ‖X t‖^2 + ‖R t‖^2) (𝓝[<] T) atTop := by
  obtain ⟨T,P,Q,L,D,Z,F,V,B,W,hc,hP,hQ,h,hgrad⟩ :=
    manifold_common (M := M) hd b hγ hφ hf ε hε
  have hi := hc.intrinsic
  obtain ⟨s,μ,_,U,hse,_⟩ := hc.model
  have hmodel := (hc.in_model hse.representation hγ).2.2.1
  obtain ⟨⟨Y,_,hY⟩,hno,he⟩ := physical (b := b) hi h
  have hm (Θ : ℝ) (hΘ : 0 < Θ) (q : ℝ) (hq : 0 < q) := hi.high_moments hΘ hq
  obtain ⟨hT,hp,hq,_,hs,hs',_,hdamp,hdiss,hloss,hbl⟩ := hi
  refine ⟨T,P,Q,L,D,Z,Y,F,V,B,W,hc,⟨s,μ,U,hse.representation,hmodel,?_⟩,hgrad,
    hT,hp,hq,hm,hs,hs',hdamp,hdiss,hloss,
    hP,hQ,hY,h,he,hno,hbl.2⟩
  exact hc.no_graph_extension hse.representation hγ ordConnected_Icc Icc_subset_Ici_self
    (right_mem_Icc.mpr hT.le) EventuallyEq.rfl EventuallyEq.rfl

theorem arbitrary_undamped (hd : 0 < d) (b : Boundary)
    (hφ : IsWeight φ) (hf : (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (φ x / x^2)) < ⊤) :
    ∃ (T : ℝ) (P Q L D Z : ℝ → Lp ℝ 2 (canonicalVolume d M)) (F V B W : ℝ × M → ℝ),
      Spectral.CommonOutcome (selfAdjoint d M b) (Spectral.nonnegative_iff.mpr (nonnegative d M b))
        (fun _ => 0) φ 0 T P Q L D ∧
      (∀ t ∈ Ico 0 T, Spectral.physicalEnergy L Q t = Spectral.physicalEnergy L Q 0) ∧
      (∀ t ∈ Ico 0 T, ‖L t‖^2 =
        ∫ y, ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖^2 ∂canonicalVolume d M) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt P (Q t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
      (cometric d M).PointwiseKirchhoff (canonicalVolume d M) (Ico 0 T) P Q Z D F V B W ∧
      ∀ t ∈ Ico 0 T, ∀ p : M, W (t,p) = 0 ∧ B (t,p) +
        (1 + ∫ y, ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖^2 ∂canonicalVolume d M) *
          (cometric d M).positiveLap (fun z => F (t,z)) p = 0 := by
  obtain ⟨T,P,Q,L,D,Z,F,V,B,W,hc,hP,hQ,h,hgrad⟩ :=
    manifold_undamped_common (M := M) hd b hφ hf
  exact ⟨T,P,Q,L,D,Z,F,V,B,W,hc,fun _ ht => hc.conserved ht,hgrad,hP,hQ,h,
    fun _ ht => physical_undamped (b := b) hc.intrinsic h ht⟩

theorem common_radii (hd : 0 < d) (b : Boundary)
    (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1 / 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : ℝ) (P Q L D Z : ℝ → Lp ℝ 2 (canonicalVolume d M)) (F V B W : ℝ × M → ℝ),
      Spectral.CommonOutcome (selfAdjoint d M b) (Spectral.nonnegative_iff.mpr (nonnegative d M b))
        (Powers.power δ σ)
        (LogWeights.weight (effectiveExponent δ σ)) ε T P Q L D ∧
      (cometric d M).PointwiseKirchhoff (canonicalVolume d M) (Ico 0 T) P Q Z D F V B W ∧
      ∀ s : ℝ, (if δ = 0 then 1 else 1 / (1 - 2 * σ)) < s → ∀ r : ℝ, 0 < r →
        ∃ x y, HasFrequencyValue (selfAdjoint d M b) (nonnegative d M b)
          (fun w => Real.exp (r * w ^ (1/s))) (P 0) x ∧
          HasFrequencyValue (selfAdjoint d M b) (nonnegative d M b)
            (fun w => Real.exp (r * w ^ (1/s))) (Q 0) y := by
  obtain ⟨T,P,Q,L,D,Z,F,V,B,W,hc,_,_,h,_⟩ :=
    manifold_power_common (M := M) hd b hδ hσ hlt ε hε
  refine ⟨T,P,Q,L,D,Z,F,V,B,W,hc,h,fun s hs r hr => ?_⟩
  obtain ⟨⟨x,hx⟩,y,hy⟩ := hc.intrinsic.power_gevrey hlt s hs r hr
  exact ⟨x,y,hx,hy⟩

theorem every_order_above_one (hd : 0 < d) (b : Boundary) :
    ∃ (T : ℝ) (P Q L D Z : ℝ → Lp ℝ 2 (canonicalVolume d M)) (F V B W : ℝ × M → ℝ),
      Spectral.CommonOutcome (selfAdjoint d M b) (Spectral.nonnegative_iff.mpr (nonnegative d M b))
        (fun _ => 0)
        (LogWeights.weight 0) 0 T P Q L D ∧
      (cometric d M).PointwiseKirchhoff (canonicalVolume d M) (Ico 0 T) P Q Z D F V B W ∧
      AllGevreyRadii (selfAdjoint d M b) (nonnegative d M b) 1 (P 0) (Q 0) ∧
      ∀ t ∈ Ico 0 T, ∀ p : M, W (t,p) = 0 ∧ B (t,p) +
        (1 + ∫ y, ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖^2 ∂canonicalVolume d M) *
          (cometric d M).positiveLap (fun z => F (t,z)) p = 0 := by
  obtain ⟨T,P,Q,L,D,Z,F,V,B,W,hc,_,_,h,_⟩ :=
    manifold_gevrey_undamped_common (M := M) hd b
  exact ⟨T,P,Q,L,D,Z,F,V,B,W,hc,h,hc.intrinsic.gevrey_undamped,
    fun _ ht => physical_undamped (b := b) hc.intrinsic h ht⟩

example (hd : 0 < d) (b : Boundary)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    Cometric.ManifoldOutcome (cometric d M).isVolume_riemannianVolume b γ φ ε :=
  manifold_blowup hd b hγ hφ hfin ε hε

example (hd : 0 < d) (b : Boundary)
    (hφ : IsWeight φ)
    (hfin : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤) :
    Cometric.ManifoldOutcome (cometric d M).isVolume_riemannianVolume b (fun _ => 0) φ 0 :=
  manifold_undamped hd b hφ hfin

example (hd : 0 < d) (b : Boundary)
    (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (ε : ℝ) (hε : 0 < ε) :
    Cometric.ManifoldGevreyOutcome (cometric d M).isVolume_riemannianVolume b
      (Powers.power δ σ) (LogWeights.weight (effectiveExponent δ σ)) ε
      (if δ = 0 then 1 else 1 / (1 - 2 * σ)) :=
  manifold_power hd b hδ hσ hlt ε hε

example (hd : 0 < d) (b : Boundary) :
    Cometric.ManifoldGevreyOutcome (cometric d M).isVolume_riemannianVolume b
      (fun _ => 0) (LogWeights.weight 0) 0 1 :=
  manifold_gevrey_undamped hd b

example (hd : 0 < d) (b : Boundary) (hγ : RegularDamping γ) (hφ : Weight φ)
    (ε : ℝ) (hε : 0 < ε) :
    CommonManifoldOutcome d M b γ φ ε ↔ Waits.criterion γ φ < ⊤ :=
  manifold_common_iff hd b hγ hφ ε hε

example (hd : 0 < d) (b : Boundary) (hφ : IsWeight φ) :
    CommonManifoldOutcome d M b (fun _ => 0) φ 0 ↔
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤ :=
  manifold_common_zero_iff hd b hφ

#print axioms Riemannian.selfAdjoint
#print axioms nonnegative
#print axioms relativelyDense
#print axioms Cometric.positiveLap_eq_flux
#print axioms Cometric.laplacian_half_domain
#print axioms Cometric.laplacian_no_form_trace
#print axioms riemannianGradient_pair
#print axioms physical
#print axioms physical_undamped
#print axioms Spectral.CommonOutcome.in_model
#print axioms Spectral.CommonOutcome.conserved
#print axioms Spectral.CommonOutcome.no_graph_extension
#print axioms common_realization
#print axioms CommonManifoldOutcome.criterion_lt_top
#print axioms manifold_common_iff
#print axioms manifold_common_zero_iff
#print axioms CommonManifoldOutcome.manifold
#print axioms manifold_common
#print axioms manifold_undamped_common
#print axioms manifold_power_common
#print axioms manifold_gevrey_undamped_common
#print axioms manifold_blowup
#print axioms manifold_undamped
#print axioms manifold_power
#print axioms manifold_gevrey_undamped
#print axioms full_weight
#print axioms arbitrary_undamped
#print axioms common_radii
#print axioms every_order_above_one

end Checks.Manifolds
