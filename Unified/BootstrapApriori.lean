module

public import Unified.BootstrapOrbitEstimate
public import Unified.BootstrapOrbitStatement
public import Unified.BootstrapArcs
public import Unified.BootstrapCertified

@[expose] public section

/-!
# Uniform a priori estimate for the signed finite chain

The constant C and the required accuracy of the two boundary
products are chosen before the phase data, the family and the
coarse constant D. The threshold for D is shared by all stage
counts, all choices of excess waits and all admissible spectra.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Cascade.PassiveRoute Weights.Coupled Weights.Phase Weights.CutReference
open Restore Metric Damping.Sparse Damping.Transfer.Modal Filter

variable {p : ℕ} [NeZero p] {a f g β E A H T d ν δ D₀ μ J ξ ρ L : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {u : Param p}

theorem a_priori
    (ha : 1 < a) (hμ : 0 < μ) (hsmall : μ ≤ ρ)
    (hf : ∀ v, (P v).b.frame = CutFrame.frame v) (hsign : ∀ j t, signs P j t 0 = 1)
    (hz : ∀ j, Profile.factors (factors u) j ∈ closedBall 1 ρ)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ (factors u) hf)
    (hb : ∀ k : EdgeTypes.K p Bool, Ideal.Bounds (base β E a f g (factors u) k) H ξ)
    (hw : Ideal.Aperture D₀ H T δ d ν ξ)
    (hcal : Calibrated X ρ L H T J)
    (hβ : β < H) (hE : E < H) (hA : 0 ≤ A) :
    ∃ C ≥ (1:ℝ), ∃ κ > (0:ℝ), ∀ K : ℕ, 2 ≤ K → Prepared (itinerary P (factors u)) K →
    ∀ σ η : ℝ, 0 < σ → 0 < η → ∀ Δ B₁ F₁ : ℝ, Δ ≤ J →
    ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Stage.Family a 𝒰 𝒮 ℋ → ∀ D ≥ C, ∀ᶠ R in atTop,
      (∀ j, Δ ≤ 𝒰 R j) →
      ∀ (l : Select.Levels) (θ μ₀ Z W J₁ Y : ℝ) (q : Passive.Constants)
        (ρ₁ L₁ : ℝ) (γ : ℝ → ℝ), 0 ≤ θ → θ ≤ κ → ρ₁ ≤ ρ →
      Select.Known X K u l θ μ₀ σ η (μ/4) Δ Z R (𝒰 R) (𝒮 R) (ℋ R)
        B₁ F₁ W J₁ Y q ρ₁ L₁ γ →
      ∀ (ω : Label → ℝ) (F : ℝ), FrequencyBox a R β A F H ω γ (𝒰 R) (𝒮 R) (ℋ R) →
      (∀ i, |ω i - R * Ω a f g (factors u) i| ≤ Δ) →
      ∀ e : ℕ → ℕ, (∀ j, e j ≤ width K) → ∀ M : ℕ,
        let c : Clock Bool p (M+1) := ⟨tags (signs P),𝒮 R,ℋ R,Weights.Phase.outgoing (𝒮 R) (ℋ R) e⟩
        Apriori c X (factors u) hf R (μ/4) d D C (𝒰 R) K e l.η ω γ := by
  have hroom := hcal.room
  have hT := (hroom.bound.trans hcal.margin.time).le
  obtain ⟨B₀,hB,χ,_,hsrc,ψ,hψ,harc⟩ := Clock.uniform_arcs hc hβ
    (hroom.positive.trans hroom.energy).le hE hw.margin hw.speed hw.width
    hw.margin (le_refl 1) T
  obtain ⟨hu,hχ⟩ := harc ψ ⟨hψ,le_rfl⟩
  obtain ⟨κ,hκ,C,hC,hi⟩ := certified_all ha hroom hμ hsmall hf hsign hz hc hA hT
    (zero_le_one.trans hB)
  refine ⟨C,hC,κ,hκ,?_⟩
  intro K hK hprep σ η hσ hη Δ B₁ F₁ hΔ 𝒰 𝒮 ℋ h D hD
  obtain ⟨v⟩ := orbit_budget hcal hw.margin hw.width hη A
  have hα : 0 < μ/4 := by positivity
  have hρ : μ/4 < ρ := by linarith only [hμ,hsmall]
  filter_upwards [hi h (width K) D hD,
    v.large_scales h hα hρ (hroom.positive.trans hroom.beta) hA hψ hroom.bound.le
      hσ hη D Δ (max B₁ F₁) K (width K)] with R hi' hR
  intro hU l θ μ₀ Z W J₁ Y q ρ₁ L₁ γ hθ hk hρ' hknown ω F hfreq hω e he M c
    z r heq hl ht hg h₀ henergy hsmall' hpass hend hbound
  have hd := dynamics_of_energy hc hw hfreq heq hl ht hg h₀ henergy hsmall'
  exact hd.improve hR hc hb hw hu hsrc hχ hcal hz hsign
    ((zero_le_one.trans hC).trans hD) hρ.le hprep hK hθ hk hknown hρ' hfreq hω
    hΔ hU rfl rfl he (hi' _ (common_allowed _ _ he) M) hg hpass hend hbound

end Kirchhoff.Unified.Stage.Bootstrap
