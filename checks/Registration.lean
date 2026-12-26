module

import Solution

/-! Direct applications of every compared theorem, with its full hypotheses. -/

noncomputable section

namespace Kirchhoff.Registration
open MeasureTheory Set
universe vGlobal kGlobal uGlobal
variable {𝕜 : Type kGlobal} {H : Type uGlobal} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H]

example [CompleteSpace H] (A : H →ₗ.[𝕜] H) (hA : IsSelfAdjoint A)
    (hn : Nonnegative A) (p q : H) {γ φ m : ℝ → ℝ}
    (hγ : DampingProfile γ) (hφ : Weight φ) (hm : Law m) (hdiv : criterion γ φ = ⊤)
    (hdata : ∃ r > (0 : ℝ), SpectralData A (fun x => r * φ x) p q) :
    ∃ P Q : ℝ → H, GlobalCurves.{vGlobal,kGlobal,uGlobal} A γ m p q P Q := by
  apply globalThreshold <;> assumption

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open Set MeasureTheory
universe vData uData

example {𝕜 : Type*} {H : Type uData} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A : H →ₗ.[𝕜] H)
    (hA : IsSelfAdjoint A) (hn : Nonnegative A) :
    (∃ (Z : Type uData) (_ : MeasurableSpace Z) (μ : Measure Z)
      (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ) (ξ : Z → ℝ), Represents A V ξ) ∧
    ∀ (Y : Type vData) [MeasurableSpace Y] (ν : Measure Y) (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν)
      (ω : Y → ℝ), Represents A U ω → ∀ (φ : ℝ → ℝ) (p q : H), SpectralData A φ p q ↔
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x^3) ∂scalarMeasure U ω p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x) ∂scalarMeasure U ω q) < ⊤ := by
  apply spectralModels <;> assumption

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set
universe kOsc uOsc vOsc

example {μ G : ℝ} (hμ : 0 < μ) (hG : 0 ≤ G) :
  ∃ κ > (0 : ℝ), ∀ (𝕜 : Type kOsc) (H : Type uOsc) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A : H →ₗ.[𝕜] H),
    IsSelfAdjoint A → Nonnegative A → ∀ (γ ρ φ m : ℝ → ℝ) (p q : H),
    Measurable (fun x : Ici (0 : ℝ) => γ x) → (∀ x ≥ 0, 0 ≤ γ x) →
    (∀ x ≥ 0, γ x ≤ G * (1+x)) →
    ∀ (hρ : Weight ρ) (hcρ : ContinuousOn ρ (Ici 1)), (∀ x ≥ 1, ρ x ≤ γ x) →
    ∀ (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1)),
    (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 / sSup ((fun t => t / (1 + ρ t)) '' Icc 1 x))
      ∂(stieltjesWeight (W := fun x => φ x + ρ x) (hφ.1.add hρ.1) (hcφ.add hcρ)).measure) = ⊤ →
    LocallyLipschitzOn (Ici 0) m → (∀ x ≥ 0, μ ≤ m x) → SpectralData A φ p q →
    ∃ P Q, GlobalCurves.{vOsc,kOsc,uOsc} A γ m p q P Q ∧
      ({s : 𝕜 | ¬ ∃ R : H →L[𝕜] H, (∀ y, (R y,y + s • R y) ∈ A.graph) ∧
        ∀ x z, (x,z) ∈ A.graph → R (z - s • x) = x} ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1 →
      (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ ρ x) →
      ∃ C > (0 : ℝ), ∀ (Y : Type vOsc) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        ∀ u v, IsSolution ν ξ (γ ∘ ξ) m (Ici 0) 0 (V p) (V q) u v →
        ∀ᵐ y ∂ν, ∀ t ≥ (0 : ℝ), ‖ξ y • u t y‖^2 + ‖v t y‖^2 ≤
          C * Real.exp (-κ * γ (ξ y) * t) * (‖ξ y • V p y‖^2 + ‖V q y‖^2)) := by
  apply globalStieltjes <;> assumption

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set Filter
open scoped Topology ContDiff

example {γ φ : ℝ → ℝ} (hγ : DampingProfile γ) (hφ : Weight φ)
    (hfin : criterion γ φ < ⊤) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ T ∈ Ioo 0 τ, ∃ f g u, AllStringData φ f g ∧ StringClassical γ u T f g ∧
      StringBlowup u T ∧ stringEnergy u 0 = 2002000 ∧
      (∃ a b, StringModes γ (Ico 0 T) f g a b ∧ StringExpansion (Ico 0 T) u a b) ∧
      (∀ J : Set ℝ, J.OrdConnected → T ∈ J → ¬ ∃ a b, StringModes γ J f g a b) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => stringMultiplier γ (timeDerivative u p.1) p.2)
        (Ico 0 T ×ˢ Icc 0 Real.pi) ∧
      (∀ t ∈ Ico 0 T,
        (∀ x ∈ Icc 0 Real.pi, HasSum (fun n => Real.sqrt (γ (frequency n)) *
          sineCoeff (timeDerivative u t) n * sineMode n x)
          (stringMultiplier (fun r => Real.sqrt (γ r)) (timeDerivative u t) x)) ∧
        HasSum (fun n => γ (frequency n) * sineCoeff (timeDerivative u t) n ^ 2)
          (stringDissipation γ u t) ∧
        IntegrableOn (fun x => stringMultiplier (fun r => Real.sqrt (γ r))
          (timeDerivative u t) x ^ 2) (Ioo 0 Real.pi) ∧
        HasDerivWithinAt (stringEnergy u) (-4 * stringDissipation γ u t) (Ici 0) t ∧
        IntervalIntegrable (stringDissipation γ u) volume 0 t ∧
        stringEnergy u t + 4 * (∫ r in (0 : ℝ)..t, stringDissipation γ u r) = stringEnergy u 0) ∧
      IntegrableOn (stringDissipation γ u) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, stringDissipation γ u t) < ε ∧
      (∃ L > 0, Tendsto (stringEnergy u) (𝓝[<] T) (𝓝 L) ∧
        L + 4 * (∫ t in Ico 0 T, stringDissipation γ u t) = stringEnergy u 0) ∧
      ∀ R : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ F : Finset ℕ, (∀ n ∈ F, R ≤ frequency n) ∧
        1001/2 ≤ ∑ n ∈ F, ((frequency n * sineCoeff (u t) n)^2 +
          sineCoeff (timeDerivative u t) n ^ 2) := by
  apply shortStringBlowup <;> assumption

example (φ : ℝ → ℝ) :
    criterion (fun _ => 0) φ = ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2) := by
  apply criterionZero

example {φ : ℝ → ℝ} (hφ : Weight φ) :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤ ↔
      ∃ T > 0, ∃ f g u, AllStringData φ f g ∧ StringClassical (fun _ => 0) u T f g ∧
        (∀ t ∈ Ico 0 T, stringEnergy u t = stringEnergy u 0) ∧ StringBlowup u T := by
  apply undampedStringBlowup
  assumption

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open Set MeasureTheory
open scoped lp

example {φ : ℝ → ℝ} (hφ : Weight φ) :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x^2)) = ⊤ ↔
      ∀ f g, (∃ r > 0, StringInitialEnergy φ r f g) → GlobalString f g := by
  apply globalStringThreshold
  assumption

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set
open scoped ContDiff
variable {M : ℕ → ℝ}

example (h : CarlemanSequence M) :
    (QuasiAnalytic M ↔ ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → (∃ B > 0, DerivativeBound M F B) →
      (∃ x, ∀ k, iteratedDeriv k F x = 0) → ∀ y, F y = 0) ∧
    (QuasiAnalytic M ↔ ¬ Summable (fun k : ℕ => M k / M (k+1))) ∧
    ∀ B : ℝ, 0 < B → (QuasiAnalytic M ↔
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (associatedLog M (x/B) / x^2)) = ⊤) := by
  apply carlemanCriteria
  assumption

example (h : CarlemanSequence M) :
    QuasiAnalytic M ↔ ∀ f g, Roumieu M f → Roumieu M g → GlobalString f g := by
  apply roumieuGlobalThreshold
  assumption

example (h : CarlemanSequence M) (hq : QuasiAnalytic M)
    {f g : ℝ → ℝ} (hf : Roumieu M f) (hg : Roumieu M g) :
    ∃ u, (∀ T > 0, StringClassical (fun _ => 0) u T f g) ∧
      (∀ t ≥ 0, ∀ q : ℝ, StringDomain q (u t) ∧ StringDomain q (timeDerivative u t)) ∧
      ∀ t ≥ 0, stringEnergy u t = stringEnergy u 0 := by
  apply roumieuGlobalSmooth <;> assumption

example (h : CarlemanSequence M) :
    ¬ QuasiAnalytic M ↔ ∃ T f g u, 0 < T ∧ Beurling M f ∧ Beurling M g ∧
      StringClassical (fun _ => 0) u T f g ∧ StringBlowup u T ∧ ¬ GlobalString f g ∧
      (∀ t ∈ Ico 0 T, stringEnergy u t = stringEnergy u 0) ∧
      ∃ φ, Weight φ ∧ (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x^2)) < ⊤ ∧
        AllStringData φ f g ∧ ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, ∀ x ≥ 1,
          associatedLog M ((k : ℝ) * x) ≤ φ x + D := by
  apply beurlingBlowup
  assumption

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open Set MeasureTheory
universe vPowers kPowers uPowers

example {γ φ : ℝ → ℝ} (hγ : DampingProfile γ) (hφ : Weight φ) :
    criterion γ φ = ⊤ ↔ ∀ f g, (∃ r > 0, StringInitialEnergy φ r f g) →
      ∃ a b, StringModes γ (Ici 0) f g a b := by
  exact dampedStringThreshold hγ hφ

example {γ : ℝ → ℝ} {M : ℕ → ℝ} {G : ℝ}
    (hM : CarlemanSequence M) (hγ : DampingProfile γ) (hb : ∀ x ≥ 1, γ x ≤ G) :
    (QuasiAnalytic M → ∀ f g, Roumieu M f → Roumieu M g → GlobalDampedString γ f g) ∧
    (¬ QuasiAnalytic M → ∀ τ > (0 : ℝ), ∃ T ∈ Ioo 0 τ, ∃ f g w,
      Beurling M f ∧ Beurling M g ∧ StringClassical γ w T f g ∧ StringBlowup w T ∧
      ∀ J : Set ℝ, J.OrdConnected → T ∈ J → ¬ ∃ u v, StringModes γ J f g u v) := by
  exact boundedCarleman hM hγ hb

example {𝕜 : Type kPowers} {H : Type uPowers} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (A : H →ₗ.[𝕜] H) (hA : IsSelfAdjoint A) (hn : Nonnegative A) {m : ℝ → ℝ} (hm : Law m)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) (p q : H)
    (hdata : ∀ (Y : Type uPowers) [MeasurableSpace Y] (ν : Measure Y)
      (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω : Y → ℝ), Represents A U ω →
      (1/4 ≤ σ ∧ InPower U ω (3/4) p ∧ InPower U ω (1/4) q) ∨
      (σ < 1/4 ∧ ∃ s > (0 : ℝ), s ≤ 1/(1-2*σ) ∧ ∀ x, x = p ∨ x = q →
        ∃ r > (0 : ℝ), MemLp (fun y => Real.exp (r * ω y^(1/s)) • U x y) 2 ν)) :
    ∃ P Q : ℝ → H, GlobalCurves.{vPowers,kPowers,uPowers} A (powerDamping δ σ) m p q P Q := by
  apply globalPowerDamping <;> assumption

example {𝕜 : Type kPowers} {H : Type uPowers} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (A : H →ₗ.[𝕜] H) (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hgap : {s : 𝕜 | ¬ ∃ R : H →L[𝕜] H, (∀ y, (R y,y + s • R y) ∈ A.graph) ∧
      ∀ x z, (x,z) ∈ A.graph → R (z - s • x) = x} ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1)
    {m : ℝ → ℝ} (hm : Law m) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hle : σ ≤ 1/2)
    (p q : H) {Y : Type vPowers} [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω : Y → ℝ} (hU : Represents A U ω)
    (hp : InPower U ω (3/4) p) (hq : InPower U ω (1/4) q) :
    ∃ P Q, UniqueEvolution U ω (powerDamping δ σ ∘ ω) m p q P Q ∧
      ∀ t > (0 : ℝ), ∀ a : ℝ, InPower U ω a (P t) ∧ InPower U ω a (Q t) := by
  exact powerSmoothing A hA hn hgap hm hδ hσ hle p q hU hp hq

example {δ σ τ ε : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hτ : 0 < τ) (hε : 0 < ε) :
    let γ := powerDamping δ σ
    ∃ (f g : ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧ f = w 0 ∧ g = timeDerivative w 0 ∧
      StringClassical γ w T f g ∧ StringBlowup w T ∧
      (∃ u v, StringModes γ (Ico 0 T) f g u v ∧ StringExpansion (Ico 0 T) w u v) ∧
      (∀ J : Set ℝ, J.OrdConnected → T ∈ J → ¬ ∃ u v, StringModes γ J f g u v) ∧
      (∀ s r : ℝ, 0 < s → 0 < r → (GevreyMoment f g s r ↔ 1/(1-2*σ) < s)) ∧
      (∀ s > 1/(1-2*σ), ∀ r > (0 : ℝ),
        Summable (fun n => Real.exp (2*r*frequency n^(1/s)) * sineCoeff f n ^ 2) ∧
        Summable (fun n => Real.exp (2*r*frequency n^(1/s)) * sineCoeff g n ^ 2)) ∧
      let d := fun t n => γ (frequency n) * sineCoeff (timeDerivative w t) n ^ 2
      (∀ t ∈ Ico 0 T, Summable (d t)) ∧ IntegrableOn (fun t => ∑' n, d t n) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, ∑' n, d t n) < ε := by
  apply singularPowerDamping <;> assumption

example {γ f g : ℝ → ℝ} (hγ : ∀ n : ℕ, 0 ≤ γ n)
    {J K : Set ℝ} (hJ : J.OrdConnected) (hK : K.OrdConnected) {u v a b : ℝ → ℕ → ℝ}
    (hu : StringModes γ J f g u v) (ha : StringModes γ K f g a b) :
    ∀ t ∈ J ∩ K, 0 ≤ t → u t = a t ∧ v t = b t := by
  apply stringModesUnique <;> assumption

example {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) :
    let γ := powerDamping δ σ
    ((∀ f g, (∀ q > (0 : ℝ), StringDomain q f ∧ StringDomain q g) →
      GlobalDampedString γ f g) ↔ 1/4 ≤ σ) ∧
    (σ < 1/4 → (∀ φ, Weight φ → (criterion γ φ = ⊤ ↔
      ¬ IntegrableOn (fun x => φ x * x^(2*σ-2)) (Ioi 1))) ∧
      ∀ s > (0 : ℝ), (∀ f g, MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) →
        MemLp g 2 (volume.restrict (Ioo 0 Real.pi)) → (∃ r > (0 : ℝ), GevreyMoment f g s r) →
        GlobalDampedString γ f g) ↔ s ≤ 1/(1-2*σ)) := by
  apply powerStringThreshold <;> assumption

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff

example :
    SeparableSpace StringHilbert ∧ ∃ A : StringHilbert →ₗ.[ℝ] StringHilbert,
      Dense (A.domain : Set StringHilbert) ∧ IsSelfAdjoint A ∧
      (∀ x : A.domain, ‖(x : StringHilbert)‖^2 ≤ inner ℝ (x : StringHilbert) (A x)) ∧
      ∀ f g, (f,g) ∈ A.graph ↔ StringPowerGraph 1 f g := by
  apply string_laplacian

example (ε : ℝ) (hε : 0 < ε) :
    ∃ (x y : StringHilbert) (T : ℝ) (u : ℝ → StringHilbert)
      (P Q : ℝ → ℝ → StringHilbert),
      0 < T ∧
      (∀ q : ℝ, 0 ≤ q → (∃ a, StringPowerGraph q x a) ∧ (∃ b, StringPowerGraph q y b)) ∧
      (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → ∃ a b : StringHilbert, ∀ n,
        sineCoeff a n = Real.exp (r * frequency n ^ (1/s)) * sineCoeff x n ∧
        sineCoeff b n = Real.exp (r * frequency n ^ (1/s)) * sineCoeff y n) ∧
      StrongFriction ε (Ico 0 T) x y u ∧
      (∃ w : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ (Function.uncurry w) (Ico 0 T ×ˢ Icc 0 Real.pi) ∧
        (∀ t ∈ Ico 0 T, u t =ᵐ[volume.restrict (Ioo 0 Real.pi)] w t ∧
          derivWithin u (Ico 0 T) t =ᵐ[volume.restrict (Ioo 0 Real.pi)] timeDerivative w t) ∧
        (∀ t ∈ Ico 0 T, w t 0 = 0 ∧ w t Real.pi = 0) ∧
        (∀ t ∈ Ico 0 T, IntegrableOn (fun z => deriv (w t) z ^ 2) (Ioo 0 Real.pi)) ∧
        ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo 0 Real.pi, ε * timeDerivative (timeDerivative w) t z +
          timeDerivative w t z + (1 + stringStrain (w t)) * (-deriv (deriv (w t)) z) = 0) ∧
      (∀ S : ℝ, 0 < S → S ≤ T → ∀ v, StrongFriction ε (Ico 0 S) x y v →
        EqOn u v (Ico 0 S)) ∧
      (∀ t ∈ Ico 0 T, P t 0 = u t ∧ Q t 0 = derivWithin u (Ico 0 T) t ∧
        ∀ q : ℝ, 0 ≤ q → StringPowerGraph q (P t 0) (P t q) ∧
          StringPowerGraph q (Q t 0) (Q t q)) ∧
      (∀ b : ℝ, 0 < b →
        Tendsto (fun t => ‖P t (1/2 + b)‖^2 + ‖Q t b‖^2) (𝓝[<] T) atTop) ∧
      (¬ ∃ a d v : StringHilbert, StringPowerGraph (1/2) a d ∧
        Tendsto (fun t => ((P t 0,P t (1/2)),Q t 0)) (𝓝[<] T) (𝓝 ((a,d),v))) ∧
      (¬ ∃ v, StrongFriction ε (Icc 0 T) x y v) ∧
      ¬ ∃ v, StrongFriction ε (Ici 0) x y v := by
  apply constant_friction_counterexample
  assumption

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set
universe uRealOp vRealOp
variable {H : Type uRealOp} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {ε : ℝ}

example (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hc : SpectralCover A) (hγ : DampingProfile γ) (hφ : Weight φ) (hε : 0 < ε) :
    OperatorBreakdown.{uRealOp,vRealOp} A γ φ ε ↔ criterion γ φ < ⊤ := by
  apply operator_threshold <;> assumption

example (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hc : SpectralCover A) (hφ : Weight φ) :
    OperatorBreakdown.{uRealOp,vRealOp} A (fun _ => 0) φ 0 ↔
    (∫⁻ r in Ici (1:ℝ), ENNReal.ofReal (φ r / r^2)) < ⊤ := by
  apply undamped_operator_threshold <;> assumption

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set
open scoped ContDiff
universe vRegion
variable {d : ℕ} {Ω : Set (RegionPoint d)}

example (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty) (dirichlet : Bool) :
    ∃ A : RegionL2 Ω →ₗ.[ℝ] RegionL2 Ω,
      VariationalLaplacian Ω dirichlet A ∧ IsSelfAdjoint A ∧ Nonnegative A ∧ SpectralCover A ∧
      (∀ γ φ : ℝ → ℝ, DampingProfile γ → Weight φ → ∀ ε : ℝ, 0 < ε →
        (OperatorBreakdown.{0,vRegion} A γ φ ε ↔ criterion γ φ < ⊤)) ∧
      ∀ φ : ℝ → ℝ, Weight φ →
        (OperatorBreakdown.{0,vRegion} A (fun _ => 0) φ 0 ↔
          (∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (φ r / r^2)) < ⊤) := by
  apply euclidean_threshold <;> assumption

example (ho : IsOpen Ω) {dirichlet : Bool}
    {A : RegionL2 Ω →ₗ.[ℝ] RegionL2 Ω} (hA : VariationalLaplacian Ω dirichlet A)
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {U : RegionL2 Ω ≃ₗᵢ[ℝ] Lp ℝ 2 ν}
    {ξ : Y → ℝ} {γ φ : ℝ → ℝ} {T : ℝ} {P Q L D : ℝ → RegionL2 Ω}
    (hU : Represents A U ξ) (hc : OperatorCoordinates U ξ γ φ T P Q L D) :
    let J := Ico 0 T
    ∃ (Z : ℝ → RegionL2 Ω) (F V B W : ℝ × RegionPoint d → ℝ),
      (∀ G ∈ ({F,V,B,W} : Set (ℝ × RegionPoint d → ℝ)), ContDiffOn ℝ ∞ G (J ×ˢ Ω)) ∧
      (∀ t ∈ J, HasDerivWithinAt Q (Z t) J t ∧
        (fun x => F (t,x)) =ᵐ[volume.restrict Ω] P t ∧
        (fun x => V (t,x)) =ᵐ[volume.restrict Ω] Q t ∧
        (fun x => B (t,x)) =ᵐ[volume.restrict Ω] Z t ∧
        (fun x => W (t,x)) =ᵐ[volume.restrict Ω] D t ∧
        let u := fun x => F (t,x)
        let strain := fun x => ∑ i, regionPartial i u x ^ 2
        IntegrableOn strain Ω ∧ (∫ x in Ω, strain x) = ‖L t‖ ^ 2 ∧
        ∀ x ∈ Ω, HasDerivWithinAt (fun s => F (s,x)) (V (t,x)) J t ∧
          HasDerivWithinAt (fun s => V (s,x)) (B (t,x)) J t ∧
          B (t,x) + 2 * W (t,x) - (1 + ∫ y in Ω, strain y) *
            (∑ i, regionPartial i (regionPartial i u) x) = 0) ∧
      (Bornology.IsBounded Ω → (∀ x ∈ frontier Ω, ∃ S ρ, RegionDefining Ω x S ρ) →
        ∀ G ∈ ({F,V,B,W} : Set (ℝ × RegionPoint d → ℝ)),
          ContDiffOn ℝ ∞ G (J ×ˢ closure Ω) ∧ ∀ t ∈ J, ∀ x ∈ frontier Ω,
            if dirichlet then G (t,x) = 0 else ∀ S ρ, RegionDefining Ω x S ρ →
              fderivWithin ℝ (fun y => G (t,y)) (closure Ω) x
                (‖gradient ρ x‖⁻¹ • gradient ρ x) = 0) := by
  exact euclidean_representatives ho hA hU hc

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory
universe uFractional

example {H : Type uFractional} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (ha : IsSelfAdjoint A) (hn : Nonnegative A) (hc : SpectralCover A)
    {δ σ ε : ℝ} (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hε : 0 < ε) :
    let γ := fun x : ℝ => δ * x ^ (2*σ)
    ∃ φ, Weight φ ∧ OperatorBreakdown.{uFractional,uFractional} A γ φ ε ∧
    ∀ (Y : Type uFractional) [MeasurableSpace Y] (ν : Measure Y) (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν)
      (ξ : Y → ℝ), Represents A U ξ → ∀ T P Q L D, OperatorCoordinates U ξ γ φ T P Q L D →
      ∀ s > (if δ = 0 then 1 else 1/(1-2*σ)), ∀ r > (0 : ℝ), ∀ x, x = P 0 ∨ x = Q 0 →
        MemLp (fun y => Real.exp (r * ξ y ^ (1/s)) • U x y) 2 ν := by
  apply operator_power_domains <;> assumption

end Kirchhoff.Registration

namespace Kirchhoff.Registration
open MeasureTheory Set Bundle
open scoped ContDiff Manifold RealInnerProductSpace
universe uGeom vGeom
variable {d : ℕ} {M : Type uGeom} [TopologicalSpace M] [ChartedSpace (ChartModel d) M]
  [IsManifold 𝓘(ℝ, ChartModel d) ∞ M]
  [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ChartModel d) ∞ (ChartModel d)
    (fun p : M => TangentSpace 𝓘(ℝ, ChartModel d) p)]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

example [Nonempty M] (hd : 0 < d) :
    ∃ (ν : Measure M) (m B : M → ChartModel d → ChartModel d →L[ℝ] ChartModel d)
      (ρ : M → ChartModel d → ℝ), MetricCharts ν m B ρ ∧
      ν.IsOpenPosMeasure ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ dirichlet : Bool, ∃ A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν,
        ManifoldLaplacian (ManifoldForm ν m B ρ dirichlet) A ∧
        IsSelfAdjoint A ∧ Nonnegative A ∧ SpectralCover A ∧
        (∀ γ φ, DampingProfile γ → Weight φ → ∀ ε > (0:ℝ),
          (OperatorBreakdown.{uGeom,vGeom} A γ φ ε ↔ criterion γ φ < ⊤)) ∧
        (∀ φ, Weight φ → (OperatorBreakdown.{uGeom,vGeom} A (fun _ => 0) φ 0 ↔
          (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x^2)) < ⊤)) ∧
        ∀ (Y : Type uGeom) [MeasurableSpace Y] (μ : Measure Y)
          (U : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ) (ξ : Y → ℝ), Represents A U ξ →
          ∀ γ φ T P Q L D, OperatorCoordinates U ξ γ φ T P Q L D →
            ManifoldClassical m ρ T P Q L D := by
  exact manifold_operators hd

end Kirchhoff.Registration

#print axioms Kirchhoff.Registration.globalThreshold
#print axioms Kirchhoff.Registration.spectralModels
#print axioms Kirchhoff.Registration.globalStieltjes
#print axioms Kirchhoff.Registration.shortStringBlowup
#print axioms Kirchhoff.Registration.criterionZero
#print axioms Kirchhoff.Registration.undampedStringBlowup
#print axioms Kirchhoff.Registration.globalStringThreshold
#print axioms Kirchhoff.Registration.carlemanCriteria
#print axioms Kirchhoff.Registration.roumieuGlobalThreshold
#print axioms Kirchhoff.Registration.roumieuGlobalSmooth
#print axioms Kirchhoff.Registration.beurlingBlowup
#print axioms Kirchhoff.Registration.dampedStringThreshold
#print axioms Kirchhoff.Registration.boundedCarleman
#print axioms Kirchhoff.Registration.globalPowerDamping
#print axioms Kirchhoff.Registration.powerSmoothing
#print axioms Kirchhoff.Registration.singularPowerDamping
#print axioms Kirchhoff.Registration.stringModesUnique
#print axioms Kirchhoff.Registration.powerStringThreshold
#print axioms Kirchhoff.Registration.string_laplacian
#print axioms Kirchhoff.Registration.constant_friction_counterexample
#print axioms Kirchhoff.Registration.operator_threshold
#print axioms Kirchhoff.Registration.undamped_operator_threshold
#print axioms Kirchhoff.Registration.euclidean_threshold
#print axioms Kirchhoff.Registration.euclidean_representatives
#print axioms Kirchhoff.Registration.operator_power_domains
#print axioms Kirchhoff.Registration.manifold_operators
