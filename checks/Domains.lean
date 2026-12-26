module

import Solution

/-! # Both boundary forms on arbitrary Euclidean open sets -/

noncomputable section
namespace Kirchhoff.Weights.Domains.Acceptance

open Set MeasureTheory Filter Damping
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {γ φ : ℝ → ℝ} {δ σ ε : ℝ}

/-- One tuple realizes all high-frequency integrals, all higher left
limits, and the missing strong trace in the actual form domain. -/
theorem full_weight (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty) (b : Boundary)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤) (hε : 0 < ε) :
    let hA := laplacian_selfAdjoint ho b
    let hn := laplacian_nonnegative ho b
    ∃ (T : ℝ) (P Q L D Z Y : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
      Spectral.CommonOutcome hA (Spectral.nonnegative_iff.mpr hn) γ φ ε T P Q L D ∧
      Spectral.PhysicalBalance L Q D T ε ∧
      0 < T ∧
      frequencyProjection hA hn (show MeasurableSet (Ici (1 : ℝ)) from measurableSet_Ici)
        (P 0) = P 0 ∧
      frequencyProjection hA hn (show MeasurableSet (Ici (1 : ℝ)) from measurableSet_Ici)
        (Q 0) = Q 0 ∧
      (∀ Θ q : ℝ, 0 < Θ → 0 < q →
        (∫⁻ t in Ici 1, ENNReal.ofReal (Real.exp (Θ * φ t) * t ^ q)
          ∂(frequencyMeasure hA hn (P 0) + frequencyMeasure hA hn (Q 0))) < ⊤) ∧
      SmoothSpectralCurve hA hn (Ico 0 T) P ∧ SmoothSpectralCurve hA hn (Ico 0 T) Q ∧
      (∀ q : ℝ, ∀ hq : 0 ≤ q, ∃ X : ℝ → powerGraph hA hn hq,
        ContDiffOn ℝ ∞ X (Ico 0 T) ∧ EqOn (fun t => (X t).val.fst) P (Ico 0 T)) ∧
      ContDiffOn ℝ ∞ D (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, HasFrequencyValue hA hn γ (Q t) (D t)) ∧
      IntegrableOn (fun t => ⟪D t,Q t⟫) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, ⟪D t,Q t⟫) ≤ ε ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt P (Q t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, (P t,Y t) ∈ (laplacian Ω b).graph ∧
        negLap (fun z => F (t,z)) =ᵐ[μ Ω] Y t ∧
        Z t + (2:ℝ) • D t + (1 + ⟪Y t,P t⟫) • Y t = 0) ∧
      (∀ s : ℝ, 0 < s → ∃ X R : ℝ → H Ω,
        (∀ t ∈ Ico 0 T, HasSpectralPower hA hn (1/2+s) (P t) (X t) ∧
          HasSpectralPower hA hn s (Q t) (R t)) ∧
        Tendsto (fun t => ‖X t‖ ^ 2 + ‖R t‖ ^ 2) (𝓝[<] T) atTop) ∧
      (∃ u : ℝ → EnergySpace Ω b, ContDiffOn ℝ ∞ u (Ico 0 T) ∧
        EqOn (embedding Ω b ∘ u) P (Ico 0 T) ∧
        ∀ x v, ¬ Tendsto (fun t => (u t,Q t)) (𝓝[<] T) (𝓝 (x,v))) ∧
      ContDiffOn ℝ ∞ L (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, HasSpectralPower hA hn (1/2) (P t) (L t) ∧
        (∫ x in Ω, gradSquare (fun z => F (t,z)) x) = ‖L t‖ ^ 2) ∧
      (∀ x y v, ¬ Tendsto (fun t => ((P t,L t),Q t)) (𝓝[<] T) (𝓝 ((x,y),v))) ∧
      PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V A W ∧
      (∀ t ∈ Ico 0 T, ∀ x ∈ Ω, A (t,x) + 2 * W (t,x) +
        (1 + ∫ y in Ω, gradSquare (fun z => F (t,z)) y) * negLap (fun z => F (t,z)) x = 0) ∧
      (Bornology.IsBounded Ω → SmoothBoundary Ω →
        ClassicalKirchhoff Ω b (Ico 0 T) P Q Z D F V A W) := by
  obtain ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,hstrain,hP,hQ,h,hclose⟩ :=
    (euclidean_common_iff hd ho hne b hγ hφ hε).mpr hfin
  have hi := hsp.intrinsic
  have hm (Θ q : ℝ) (hΘ : 0 < Θ) (hq : 0 < q) := hi.high_moments hΘ hq
  obtain ⟨Y,_,hy⟩ := h.strong (b := b) ho hi.2.2.2.2.1
  have hu := laplacian_no_form_trace (ho := ho) hi
  obtain ⟨hT,hp,hq,_,hs,hs',hc,hmul,hint,hloss,hdiv⟩ := hi
  exact ⟨T,P,Q,L,D,Z,Y,F,V,A,W,hsp,hsp.balance,hT,hp,hq,hm,hs,hs',fun _ hq => hs.graph hq,
    hc,hmul,hint,hloss,hP,hQ,
    hy,hdiv.2,hu,hsp.smooth,fun t ht => ⟨hsp.strain t ht,hstrain t ht⟩,
    hdiv.no_graph_trace hT hsp.strain,h,fun _ ht _ he => h.interior ho Subset.rfl ht he,hclose⟩

/-- A concrete spectral solution exists. Every representation has the
same curves and multipliers. No spectral evolution with these data extends to T. -/
theorem spectral_witness (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty) (b : Boundary)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤) (hε : 0 < ε) :
    ∃ (T : ℝ) (P Q L D Z : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
      Spectral.CommonOutcome (laplacian_selfAdjoint ho b)
        (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b)) γ φ ε T P Q L D ∧
      PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V A W ∧
      (∃ (s : Set (H Ω)) (ν : s → Measure Spectral.UnitInterval),
        (∀ i, IsFiniteMeasure (ν i)) ∧
        ∃ U : H Ω ≃ₗᵢ[ℝ] Lp ℝ 2 (Damping.DirectSum.measure ν),
          Spectral.SmoothEvolution (laplacian Ω b) U (Spectral.grid s) (γ ∘ Spectral.grid s)
            T P Q ∧ SpectralTail.OperatorBlowup U (Spectral.grid s) T P Q) ∧
      ∀ (Y : Type*) [MeasurableSpace Y] (ν : Measure Y)
        (U : H Ω ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ), Spectral.Represents (laplacian Ω b) U ξ →
        Spectral.SmoothEvolution (laplacian Ω b) U ξ (γ ∘ ξ) T P Q ∧
        (∀ t ∈ Ico 0 T, Spectral.Multiplies U ξ (P t) (L t) ∧
          Spectral.Multiplies U (γ ∘ ξ) (Q t) (D t)) ∧
        ∀ J : Set ℝ, J.OrdConnected → T ∈ J →
          ¬ ∃ R S, Spectral.Evolution U ξ (γ ∘ ξ) (fun s => 1+s) J (P 0) (Q 0) R S := by
  obtain ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,_,_,_,h,_⟩ :=
    (euclidean_common_iff hd ho hne b hγ hφ hε).mpr hfin
  refine ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,h,hsp.model,?_⟩
  intro Y inst ν U ξ hU
  obtain ⟨he,_,_,_,_,hn,_⟩ := hsp.in_model hU hγ
  exact ⟨he,fun _ ht => hsp.multipliers hU ht,hn⟩

/-- Smoothness on the closure, both boundary alternatives, and the
interior limits of the traces for the full family of damping laws. -/
theorem bounded_smooth (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty) (b : Boundary)
    (hb : Bornology.IsBounded Ω) (hs : SmoothBoundary Ω)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤) (hε : 0 < ε) :
    ∃ (T : ℝ) (P Q L D Z : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
      Spectral.CommonOutcome (laplacian_selfAdjoint ho b)
        (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b)) γ φ ε T P Q L D ∧
      PointwiseKirchhoff Ω (closure Ω) (Ico 0 T) P Q Z D F V A W ∧
      ContDiffOn ℝ ∞ F (Ico 0 T ×ˢ closure Ω) ∧
      ∀ t ∈ Ico 0 T, ∀ x ∈ frontier Ω,
          (∃ n, IsInwardUnitNormal Ω x n) ∧
            ∀ G ∈ ({F,V,A,W} : Set (ℝ × Space d → ℝ)),
              (b = .dirichlet → G (t,x) = 0 ∧ Tendsto (fun y => G (t,y)) (𝓝[Ω] x) (𝓝 0)) ∧
              (b = .neumann → ∀ n, IsInwardUnitNormal Ω x n →
                fderivWithin ℝ (fun y => G (t,y)) (closure Ω) x n = 0 ∧
                Tendsto (fun z => fderiv ℝ (fun y => G (t,y)) z n) (𝓝[Ω] x) (𝓝 0)) := by
  obtain ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,_,_,_,_,hclose⟩ :=
    (euclidean_common_iff hd ho hne b hγ hφ hε).mpr hfin
  have h := hclose hb hs
  exact ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,h.1,h.1.1,fun _ ht _ hx => h.boundary_limits ho hs ht hx⟩

/-- Arbitrary undamped weights and the undamped equation at every point. -/
theorem arbitrary_undamped (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty) (b : Boundary)
    (hφ : IsWeight φ) (hfin : FiniteWeight φ) :
    ∃ (T : ℝ) (P Q L D Z : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
      Spectral.CommonOutcome (laplacian_selfAdjoint ho b)
        (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b))
        (fun _ => 0) φ 0 T P Q L D ∧
      (∀ t ∈ Ico 0 T, Spectral.physicalEnergy L Q t = Spectral.physicalEnergy L Q 0) ∧
      PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V A W ∧
      ∀ t ∈ Ico 0 T, ∀ x ∈ Ω, W (t,x) = 0 ∧
        A (t,x) + (1 + ∫ y in Ω, gradSquare (fun z => F (t,z)) y) *
          negLap (fun z => F (t,z)) x = 0 := by
  obtain ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,_,_,_,h,_⟩ :=
    (euclidean_common_zero_iff hd ho hne b hφ).mpr hfin
  refine ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,fun _ ht => hsp.conserved ht,h,?_⟩
  intro t ht x hx
  have he := h.undamped ho hsp.intrinsic Subset.rfl subset_closure ht hx
  rwa [negLapWithin_eq ho Subset.rfl hx] at he

/-- Arbitrary constant friction and arbitrary weights with finite Dini
integral give an ordinary physical damping term. -/
theorem constant_friction (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) (hδ : 0 ≤ δ) (hφ : IsWeight φ)
    (hfin : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤) (hε : 0 < ε) :
    ∃ (T : ℝ) (P Q L D Z : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
      Spectral.CommonOutcome (laplacian_selfAdjoint ho b)
        (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b))
        (fun _ => δ) φ ε T P Q L D ∧
      PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V A W ∧
      ∀ t ∈ Ico 0 T, ∀ x ∈ Ω, W (t,x) = δ * V (t,x) ∧
        A (t,x) + 2 * δ * V (t,x) +
          (1 + ∫ y in Ω, gradSquare (fun z => F (t,z)) y) *
            negLap (fun z => F (t,z)) x = 0 := by
  obtain ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,_,_,_,h,_⟩ :=
    (euclidean_common_friction_iff hd ho hne b hδ hφ hε).mpr
      ((Threshold.zero_finite_iff hφ).mp hfin)
  refine ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,h,?_⟩
  intro t ht x hx
  have hw := h.friction ho hsp.intrinsic Subset.rfl subset_closure ht hx
  refine ⟨hw,?_⟩
  rw [mul_assoc,← hw]
  exact h.interior ho Subset.rfl ht hx

/-- All radii and orders apply to one pair, including zero damping.
Boundedness and smoothness are needed only for the additional trace. -/
theorem common_radii (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty) (b : Boundary)
    (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hε : 0 < ε) :
    let hA := laplacian_selfAdjoint ho b
    let hn := laplacian_nonnegative ho b
    ∃ (T : ℝ) (P Q L D Z : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
      Spectral.CommonOutcome hA (Spectral.nonnegative_iff.mpr hn) (Powers.power δ σ)
        (LogWeights.weight (effectiveExponent δ σ)) ε T P Q L D ∧
      (∀ s : ℝ, (if δ = 0 then 1 else 1 / (1 - 2 * σ)) < s → ∀ r : ℝ, 0 < r →
        (∃ y, HasFrequencyValue hA hn (fun t => Real.exp (r * t ^ (1/s))) (P 0) y) ∧
          ∃ y, HasFrequencyValue hA hn (fun t => Real.exp (r * t ^ (1/s))) (Q 0) y) ∧
      PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V A W ∧
      (Bornology.IsBounded Ω → SmoothBoundary Ω →
        ClassicalKirchhoff Ω b (Ico 0 T) P Q Z D F V A W) := by
  obtain ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,_,_,_,h,hclose⟩ :=
    euclidean_common_power hd ho hne b hδ hσ hlt hε
  exact ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,hsp.intrinsic.power_gevrey hlt,h,hclose⟩

/-- All orders with the effective critical exponent at positive friction. -/
theorem positive_power (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty) (b : Boundary)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hε : 0 < ε) :
    EuclideanGevreyOutcome ho b (Powers.power δ σ)
      (LogWeights.weight σ) ε (1 / (1 - 2 * σ)) := by
  simpa only [effectiveExponent_of_pos hδ, ite_eq_right hδ.ne'] using
    euclidean_power_blowup hd ho hne b hδ.le hσ hlt hε

/-- One pair belongs to every exponential class above order one.
Both the smoothness and the chosen boundary trace concern the same F. -/
theorem undamped_boundary (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty) (b : Boundary)
    (hb : Bornology.IsBounded Ω) (hs : SmoothBoundary Ω) :
    let hA := laplacian_selfAdjoint ho b
    let hn := laplacian_nonnegative ho b
    ∃ (T : ℝ) (P Q L D Z : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
      Spectral.CommonOutcome hA (Spectral.nonnegative_iff.mpr hn) (fun _ => 0)
        (LogWeights.weight 0) 0 T P Q L D ∧
      (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r →
        (∃ y, HasFrequencyValue hA hn (fun t => Real.exp (r * t ^ (1/s))) (P 0) y) ∧
          ∃ y, HasFrequencyValue hA hn (fun t => Real.exp (r * t ^ (1/s))) (Q 0) y) ∧
      ClassicalKirchhoff Ω b (Ico 0 T) P Q Z D F V A W ∧
      ContDiffOn ℝ ∞ F (Ico 0 T ×ˢ closure Ω) ∧
      ∀ t ∈ Ico 0 T, ∀ x ∈ frontier Ω,
        (b = .dirichlet → F (t,x) = 0) ∧
        (b = .neumann → ∀ n, IsInwardUnitNormal Ω x n →
          fderivWithin ℝ (fun y => F (t,y)) (closure Ω) x n = 0) := by
  obtain ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,_,_,_,_,hclose⟩ :=
    euclidean_common_gevrey_zero hd ho hne b
  have h := hclose hb hs
  refine ⟨T,P,Q,L,D,Z,F,V,A,W,hsp,hsp.intrinsic.gevrey_undamped,h,h.1.1,?_⟩
  intro t ht x hx
  have htr := (h.2 t ht).1
  constructor
  · rintro rfl
    exact htr x hx
  · rintro rfl
    exact htr x hx

end Kirchhoff.Weights.Domains.Acceptance

#print axioms Kirchhoff.Weights.Domains.Acceptance.full_weight
#print axioms Kirchhoff.Weights.Domains.Acceptance.spectral_witness
#print axioms Damping.Spectral.CommonOutcome.in_model
#print axioms Damping.Spectral.CommonOutcome.conserved
#print axioms Damping.Spectral.OperatorExample.common
#print axioms Kirchhoff.Weights.Domains.Acceptance.bounded_smooth
#print axioms Kirchhoff.Weights.Domains.ClassicalKirchhoff.boundary_limits
#print axioms Kirchhoff.Weights.SmoothSpectralCurve.graph
#print axioms Kirchhoff.Weights.Domains.Acceptance.constant_friction
#print axioms Kirchhoff.Weights.Domains.euclidean_friction
#print axioms Kirchhoff.Weights.Domains.PointwiseKirchhoff.friction
#print axioms Kirchhoff.Weights.Domains.Acceptance.arbitrary_undamped
#print axioms Kirchhoff.Weights.Domains.Acceptance.common_radii
#print axioms Kirchhoff.Weights.Domains.Acceptance.positive_power
#print axioms Kirchhoff.Weights.Domains.Acceptance.undamped_boundary
#print axioms Kirchhoff.Weights.Domains.PointwiseKirchhoff.strong
#print axioms Kirchhoff.Weights.Domains.PointwiseKirchhoff.strain_curve
#print axioms Kirchhoff.Weights.Domains.euclidean_common_friction_iff
#print axioms Kirchhoff.Weights.Domains.euclidean_common_gevrey_zero
#print axioms Kirchhoff.Weights.Domains.euclidean_common_iff
#print axioms Kirchhoff.Weights.Domains.euclidean_common_zero_iff
#print axioms Kirchhoff.Weights.Domains.euclidean_common_power
#print axioms Kirchhoff.Weights.Domains.euclidean_common_example
#print axioms Kirchhoff.Weights.Domains.EuclideanCommonOutcome.outcome
#print axioms Kirchhoff.Weights.Domains.EuclideanCommonOutcome.criterion_lt_top
#print axioms Kirchhoff.Weights.Domains.euclidean_blowup
#print axioms Kirchhoff.Weights.Domains.euclidean_blowup_zero
#print axioms Kirchhoff.Weights.Domains.euclidean_power_blowup
#print axioms Kirchhoff.Weights.Domains.euclidean_gevrey_zero
#print axioms Kirchhoff.Weights.Domains.PointwiseKirchhoff.undamped
#print axioms Kirchhoff.Weights.Domains.laplacian_relativelyDense
#print axioms Kirchhoff.Weights.Domains.laplacian_graph
#print axioms Kirchhoff.Weights.Domains.laplacian_half_domain
#print axioms Kirchhoff.Weights.Domains.laplacian_no_form_trace
#print axioms Kirchhoff.Weights.Domains.SmoothBoundary.exists_unitNormal
#print axioms Kirchhoff.Weights.Domains.kirchhoff_open_or_closure
#print axioms Kirchhoff.Weights.IntrinsicOutcome.high_moments
#print axioms Kirchhoff.Weights.IntrinsicOutcome.full_left_limit
#print axioms Kirchhoff.Weights.IntrinsicOutcome.no_energy_trace
