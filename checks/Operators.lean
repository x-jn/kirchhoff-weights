module

import Solution

/-! The same curves satisfy the strong equation in the original Hilbert space,
without selecting a spectral representation or an eigenbasis in the hypotheses. -/

noncomputable section
open Kirchhoff Kirchhoff.Weights Kirchhoff.Threshold Damping Damping.Spectral
open MeasureTheory Filter Set
open scoped InnerProductSpace ContDiff Topology

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {ε : ℝ}

example (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (frequencySpectrum A)) (hγ : RegularDamping γ)
    (hφ : IsWeight φ) (hε : 0 < ε) (hf : Kirchhoff.Threshold.integral γ φ < ⊤) :
    let n := nonnegative_iff.mp hn
    let π := frequencyProjection hA n (show MeasurableSet (Ici (1:ℝ)) from measurableSet_Ici)
    ∃ T : ℝ, ∃ P Q L D R Z : ℝ → H,
      0 < T ∧ π (P 0) = P 0 ∧ π (Q 0) = Q 0 ∧
      (∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
        (∫⁻ r in Ici (1:ℝ), ENNReal.ofReal (Real.exp (Θ * φ r) * r ^ q)
          ∂(frequencyMeasure hA n (P 0) + frequencyMeasure hA n (Q 0))) < ⊤) ∧
      SmoothSpectralCurve hA n (Ico 0 T) P ∧ SmoothSpectralCurve hA n (Ico 0 T) Q ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt P (Q t) (Ico 0 T) t ∧
        HasDerivWithinAt Q (Z t) (Ico 0 T) t ∧ (P t,R t) ∈ A.graph ∧
        HasSpectralPower hA n (1/2) (P t) (L t) ∧ HasFrequencyValue hA n γ (Q t) (D t) ∧
        Z t + (2:ℝ) • D t + (1 + ‖L t‖^2) • R t = 0) ∧
      IntegrableOn (fun t => ⟪D t,Q t⟫_ℝ) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, ⟪D t,Q t⟫_ℝ) ≤ ε ∧
      (∀ t ∈ Ico 0 T, physicalEnergy L Q t + 4 * (∫ r in (0:ℝ)..t, ⟪D r,Q r⟫_ℝ) =
        physicalEnergy L Q 0) ∧
      (∀ x v, ¬ (Tendsto L (𝓝[<] T) (𝓝 x) ∧ Tendsto Q (𝓝[<] T) (𝓝 v))) ∧
      ∀ σ : ℝ, 0 < σ → ∃ X V : ℝ → H,
        (∀ t ∈ Ico 0 T, HasSpectralPower hA n (1/2+σ) (P t) (X t) ∧
          HasSpectralPower hA n σ (Q t) (V t)) ∧
        Tendsto (fun t => ‖X t‖^2 + ‖V t‖^2) (𝓝[<] T) atTop := by
  intro n π
  obtain ⟨T,P,Q,L,D,h⟩ := (common_operator_iff hA hn hrel hγ hφ hε).mpr hf
  obtain ⟨R,Z,_,_,he⟩ := h.equation
  obtain ⟨ht,hp,hq,_,hp',hq',_,hd,hi,hl,_,hb⟩ := h.intrinsic
  refine ⟨T,P,Q,L,D,R,Z,ht,hp,hq,h.data,hp',hq',?_,hi,hl,h.balance.balance,h.noTrace,hb⟩
  intro t h'
  obtain ⟨hx,hv,hr,hz⟩ := he t h'
  exact ⟨hx,hv,hr,h.strain t h',hd t h',hz⟩

example (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (frequencySpectrum A)) (hφ : IsWeight φ)
    (hf : (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (φ x / x^2)) < ⊤) :
    ∃ T : ℝ, ∃ P Q L D : ℝ → H, CommonOutcome hA hn (fun _ => 0) φ 0 T P Q L D ∧
      (∀ t ∈ Ico 0 T, physicalEnergy L Q t = physicalEnergy L Q 0) ∧
      (∀ x v, ¬ (Tendsto L (𝓝[<] T) (𝓝 x) ∧ Tendsto Q (𝓝[<] T) (𝓝 v))) := by
  obtain ⟨T,P,Q,L,D,h⟩ := (common_undamped_iff hA hn hrel hφ).mpr hf
  exact ⟨T,P,Q,L,D,h,fun _ ht => h.conserved ht,h.noTrace⟩

example (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (frequencySpectrum A)) (hγ : RegularDamping γ)
    (hφ : Weight φ) (hε : 0 < ε) :
    OperatorExample hA hn γ φ ε ↔ Waits.criterion γ φ < ⊤ :=
  operator_criterion hA hn hrel hγ hφ hε

example (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (frequencySpectrum A)) (hγ : RegularDamping γ)
    (hφ : IsWeight φ) (hε : 0 < ε) (hf : Kirchhoff.Threshold.integral γ φ < ⊤)
    {Y : Type v} [MeasurableSpace Y] {ν : Measure Y}
    (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ) (hU : Represents A U ξ) :
    ∃ T : ℝ, ∃ P Q L D : ℝ → H, CommonOutcome hA hn γ φ ε T P Q L D ∧
      SmoothEvolution A U ξ (γ ∘ ξ) T P Q ∧
      Damping.SpectralTail.OperatorBlowup U ξ T P Q ∧
      ∀ J : Set ℝ, J.OrdConnected → T ∈ J →
        ¬ ∃ R S, Evolution U ξ (γ ∘ ξ) (fun s => 1+s) J (P 0) (Q 0) R S := by
  obtain ⟨T,P,Q,L,D,h⟩ := (common_operator_iff hA hn hrel hγ hφ hε).mpr hf
  obtain ⟨he,hb,_,_,_,ht,_⟩ := h.in_model hU hγ
  exact ⟨T,P,Q,L,D,h,he,hb,ht⟩


example (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (frequencySpectrum A)) (hγ : RegularDamping γ)
    (hφ : IsWeight φ) (hε : 0 < ε) (hf : Kirchhoff.Threshold.integral γ φ < ⊤) :
    ∃ T E : ℝ, ∃ P Q L D : ℝ → H, CommonOutcome hA hn γ φ ε T P Q L D ∧
      0 < E ∧ Tendsto (physicalEnergy L Q) (𝓝[<] T) (𝓝 E) ∧
      E + 4 * (∫ t in Ico 0 T, ⟪D t,Q t⟫_ℝ) = physicalEnergy L Q 0 ∧
      ∀ B : ℝ, ∀ t ∈ Ico 0 T,
        0 < (frequencyMeasure hA (nonnegative_iff.mp hn) (P t) +
          frequencyMeasure hA (nonnegative_iff.mp hn) (Q t)) (Ioi B) := by
  obtain ⟨T,P,Q,L,D,h⟩ := (common_operator_iff hA hn hrel hγ hφ hε).mpr hf
  obtain ⟨E,hE,ht,he,_⟩ := h.retained
  exact ⟨T,E,P,Q,L,D,h,hE,ht,he,fun B _ hu => h.unbounded B hu⟩

#print axioms Damping.Spectral.operator_blowup
#print axioms Damping.Spectral.operator_criterion
#print axioms Damping.Spectral.operator_undamped
#print axioms Damping.Spectral.common_operator_iff
#print axioms Damping.Spectral.common_undamped_iff
#print axioms Damping.Spectral.CommonOutcome.high
#print axioms Damping.Spectral.CommonOutcome.in_model
#print axioms Damping.Spectral.CommonOutcome.data
#print axioms Damping.Spectral.CommonOutcome.same_null_sets
#print axioms Damping.Spectral.CommonOutcome.equation
#print axioms Damping.Spectral.CommonOutcome.graph_equation
#print axioms Damping.Spectral.CommonOutcome.no_graph_limit
#print axioms Damping.Spectral.CommonOutcome.graph_divergence
#print axioms Damping.Spectral.CommonOutcome.conserved
#print axioms Damping.Spectral.CommonOutcome.retained
#print axioms Damping.Spectral.CommonOutcome.multiplier_support
#print axioms Damping.Spectral.CommonOutcome.unbounded
#print axioms Damping.Clusters.Certified.packet_plans
#print axioms Damping.Clusters.Certified.PacketScale.Prior.correct
#print axioms Damping.Clusters.Certified.PacketScale.Prior.finish
#print axioms Damping.Clusters.Certified.PacketScale.Prior.tests
#print axioms Damping.Clusters.Certified.PacketScale.Prior.single
#print axioms Damping.Clusters.Certified.PacketScale.Prior.proposal
#print axioms Damping.Clusters.Certified.PacketScale.Prior.hold
#print axioms Damping.Clusters.Certified.PacketScale.Prior.new_edge
#print axioms Damping.Clusters.Certified.PacketScale.Prior.active_shots
