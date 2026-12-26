module

import Solution

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Threshold Kirchhoff.Unified
open Damping.String Damping.Terminal Damping.Spectral Damping.SpectralTail
open MeasureTheory Set Filter
open scoped Topology ContDiff

universe v

/-- The family precedes ε and R₀. No regularity of g occurs. -/
example :
    ∃ a L U A μ : ℝ, 1 < a ∧ a < 2 ∧ 0 < L ∧ L < U ∧ 2 + a * U ≤ A ∧ 0 < μ ∧
      ∀ ϑ : ℝ, ϑ < 1 → ∃ Ω₀ : Label → ℝ,
        (∀ i, L * a^i.1 ≤ Ω₀ i ∧ Ω₀ i ≤ U * a^i.1) ∧
        ∀ (g : ℝ → ℝ) (V S H : ℝ → ℕ → ℝ), Stage.WaitFamily a A ϑ g V S H →
          SpectralWaitingConclusion.{v} a L A μ Ω₀ g H :=
  fixed_family_models

example :
    ∃ a L A μ : ℝ, 1 < a ∧ 0 < L ∧ L < A ∧ 0 < μ ∧
      ∃ Ω₀ : Label → ℝ, ∀ H : ℝ → ℕ → ℝ,
      (∀ᶠ R : ℝ in atTop, ∀ j, Real.sqrt (Damping.Waits.freq R a j) ≤ H R j ∧
        H R j ≤ H R (j+1)) →
      (∀ᶠ R : ℝ in atTop, Summable (fun j => H R j / Damping.Waits.freq R a j)) →
      Tendsto (fun R => ∑' j, H R j / Damping.Waits.freq R a j) atTop (𝓝 0) →
      SpectralWaitingConclusion.{v} a L A μ Ω₀ (fun _ => 0) H :=
  square_root_waits_models

/-- The same data and the same actual field appear in every clause. -/
example {a L A μ : ℝ} {Ω₀ : Label → ℝ} {g : ℝ → ℝ} {H : ℝ → ℕ → ℝ}
    (h : SpectralWaitingConclusion.{v} a L A μ Ω₀ g H) {ε : ℝ} (he : 0 < ε) :
    ∃ R₀ ≥ (1 : ℝ), ∀ R ≥ R₀, ∃ (k : Label → ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ),
      T ∈ Ioo 0 ε ∧ Function.Injective k ∧
      (∀ i : Label, (L/2) * Damping.Waits.freq R a i.1 ≤ (k i : ℝ) ∧
        (k i : ℝ) ≤ A * Damping.Waits.freq R a i.1) ∧
      (∀ n ∉ range k, sineCoefficient (u 0) n = 0 ∧ sineCoefficient (velocity u 0) n = 0) ∧
      (∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) →
        |sineCoefficient (u 0) (k i)| + |sineCoefficient (velocity u 0) (k i)| ≤
          16000 * Real.exp (-μ * H R (i.1-1))) ∧
      Damping.String.Classical g u T (u 0) (velocity u 0) ∧
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 Real.pi) ∧
      (∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun r => coeff (u r) n)
        (coeff (velocity u t) n) (Ici 0) t) ∧
      (∀ t ∈ Ico 0 T, Summable (fun n =>
        g (freq n) * derivWithin (fun r => coeff (u r) n) (Ici 0) t ^ 2)) ∧
      IntegrableOn (coefficientLoss g u) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, ∑' n, g (freq n) *
        derivWithin (fun r => coeff (u r) n) (Ici 0) t ^ 2) < ε ∧
      NoStrongTrace u T ∧
      (∀ q : ℝ, 0 < q → Tendsto (fun t =>
        normSq (1/2+q) (u t) + normSq q (velocity u t)) (𝓝[<] T) atTop) ∧
      (∀ T' > T, ∀ z : ℝ → ℝ → ℝ, z 0 =ᵐ[stringMeasure] u 0 →
        velocity z 0 =ᵐ[stringMeasure] velocity u 0 →
        ¬ ∃ U V W D, StrongWave g z T' U V W D) ∧
      AllModels.{v} k μ 16000 (H R) g T u := by
  obtain ⟨R₀,hR,hall⟩ := h ε he
  refine ⟨R₀,hR,?_⟩
  intro R hR'
  obtain ⟨k,T,u,hw⟩ := hall R hR'
  have hd := hw.wave.data
  have hp := hw.wave.physical
  exact ⟨k,T,u,hw.duration,hd.injective,hd.location,hd.outside,hd.estimate,hp.equation,
    hp.equation.smooth,fun _ ht => (hw.coefficients _ ht).1,
    fun _ ht => (hw.coefficients _ ht).2,hw.integrable,hw.loss,hp.noTrace,hp.blowup,
    hw.maximal,hw.models⟩

section
variable {a L A μ R ε T : ℝ} {Ω₀ : Label → ℝ} {H : ℕ → ℝ} {k : Label → ℕ}
    {g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

example (h : WaitingWave.{v} a L A μ Ω₀ (fun _ => 0) H ε R k T u) :
    SmoothSolution u T (u 0) (velocity u 0) ∧
    (∀ t ∈ Ico 0 T, doubledEnergy u t = 2002000) ∧
    ∀ t, coefficientLoss (fun _ => 0) u t = 0 :=
  h.undamped

/-- The order of the representation quantifier matters. A competing
graph solution may choose different representatives even at time zero. -/
example (h : WaitingWave.{v} a L A μ Ω₀ g H ε R k T u) :
    ∃ U V W D, StrongWave g u T U V W D ∧
    ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
      (F : Dirichlet.H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ),
      ∀ hF : Represents (Damping.Friction.powerOperator 1) F ξ,
      SmoothEvolution (Damping.Friction.powerOperator 1) F ξ (g ∘ ξ) T
        (fun t => U t 0) (fun t => V t 0) ∧
      Damping.Local.IsGraphSolution ν ξ (g ∘ ξ) (fun r => 1+r) (Ico 0 T) 0
        (F (U 0 0)) (F (V 0 0)) (fun t => F (U t 0)) (fun t => F (V t 0)) ∧
      OperatorBlowup F ξ T (fun t => U t 0) (fun t => V t 0) ∧
      (∀ t ∈ Ico 0 T, ∀ᵐ y ∂ν, ξ y ∉ range (fun i => (k i : ℝ)) →
        F (U t 0) y = 0 ∧ F (V t 0) y = 0) ∧
      (∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) →
        ‖Damping.Clusters.projection F ξ hF.1 {(k i : ℝ)} (U 0 0)‖ +
        ‖Damping.Clusters.projection F ξ hF.1 {(k i : ℝ)} (V 0 0)‖ ≤
          16000 * Real.exp (-μ * H (i.1-1))) ∧
      (∀ φ : ℝ → ℝ, AllWeights φ (sineCoefficient (u 0)) (sineCoefficient (velocity u 0)) →
        ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
        (∫⁻ r, ENNReal.ofReal (Real.exp (Θ * φ r) * r ^ q)
          ∂(scalarMeasure F ξ (U 0 0) + scalarMeasure F ξ (V 0 0))) < ⊤) ∧
      (∀ t ∈ Ico 0 T, Integrable (fun y => g (ξ y) * ‖F (V t 0) y‖^2) ν) ∧
      IntegrableOn (fun t => ∫ y, g (ξ y) * ‖F (V t 0) y‖^2 ∂ν) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, ∫ y, g (ξ y) * ‖F (V t 0) y‖^2 ∂ν) < ε ∧
      ∀ J : Set ℝ, J.OrdConnected → T ∈ J → ∀ f z : Y → ℝ,
        ⇑(F (U 0 0)) =ᵐ[ν] f → ⇑(F (V 0 0)) =ᵐ[ν] z →
        ¬ ∃ x y, Damping.Local.IsGraphSolution ν ξ (g ∘ ξ) (fun r => 1+r) J 0 f z x y := by
  obtain ⟨U,V,W,D,hw,_,hall⟩ := h.models
  refine ⟨U,V,W,D,hw,?_⟩
  intro Y inst ν F ξ hF
  obtain ⟨hs,hsp,hest,hwt,_,hr,hi,he⟩ := hall Y ν F ξ hF
  exact ⟨hs.smooth,hs.graph,hs.blowup,hsp,hest,hwt,fun _ ht => (hr _ ht).1,hi,
    by rw [he]; exact h.loss,hs.no_graph⟩

end

#print axioms Kirchhoff.Unified.Stage.WaitFamily.linear_growth
#print axioms Kirchhoff.Unified.Stage.WaitFamily.restricted
#print axioms Damping.String.StrongWave.solves
#print axioms Damping.Terminal.FamilySolution.strong_agree
#print axioms Damping.Terminal.FamilySolution.no_strong_extension
#print axioms Damping.Terminal.FamilySolution.no_operator_subsequence
#print axioms Damping.Terminal.FamilySolution.integrated_loss
#print axioms Damping.Terminal.sineModel_represents
#print axioms Damping.String.Solves.positive
#print axioms Damping.Terminal.replace_modal_damping
#print axioms Damping.Terminal.replace_graph_damping
#print axioms Damping.Spectral.SmoothEvolution.graph
#print axioms Damping.Terminal.model_singularity
#print axioms Damping.String.StrongWave.rate_in_model
#print axioms Damping.Terminal.sine_measure
#print axioms Damping.Terminal.sine_moment
#print axioms Damping.Terminal.all_weights_in_model
#print axioms Damping.Terminal.FamilySolution.projected_support
#print axioms Damping.Terminal.FamilySolution.projected_estimate
#print axioms Damping.Terminal.FamilySolution.all_models
#print axioms Kirchhoff.Threshold.waiting_conditions
#print axioms Kirchhoff.Threshold.WaitingConclusion.spectral
#print axioms Kirchhoff.Threshold.fixed_family_models
#print axioms Kirchhoff.Threshold.square_root_waits_models
#print axioms Kirchhoff.Threshold.WaitingWave.undamped
