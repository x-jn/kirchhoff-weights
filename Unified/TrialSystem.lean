module

public import Unified.BootstrapSmall
public import Unified.TrialSigned

@[expose] public section

/-!
# One choice of active constants for every signed prefix

The norm C is a bound for the inverse. The independent bound D
controls a solved orbit. Selecting the trial radius J uses both
constants and the already fixed coefficient of the energy error.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.UniformInverse Cascade.EdgeTypes Cascade.Factors
open Cascade.MarkTemplates Weights.Inverse Weights.CutReference
open Restore Metric Filter Bootstrap
open scoped Topology

variable {p : ℕ} [NeZero p] {a f g β E η L A T₀ B₀ d D₀ μ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P} {b : Values p}

/-- A common choice of inverse and accuracy bound for all prefixes
at the current scale. -/
structure TrialData (X : Four m P) (b : Values p)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (R μ A T₀ ν D C L Λ κₜ H₀ B₀ κ : ℝ)
    (q : Passive.Constants) (K W : ℕ) (U S₀ H₁ : ℕ → ℝ) : Prop where
  scales : Threshold a R (μ/4) μ β E A T₀ ν D L Λ κₜ H₀ q K W U S₀ H₁
  stages : ∀ u : ℕ → ℕ, Allowed S₀ H₁ W u → ∀ M : ℕ,
    let c : Clock Bool p (M+1) := ⟨tags (signs P),S₀,H₁,u⟩
    let ref := signedTable c.m b X hf
    Regular ref I (μ/4) L (closedBall (β,E) ν) ∧
    ExternalSize ref I μ L (closedBall (β,E) ν) ∧
    CommonMark ref I μ L (closedBall (β,E) ν) ∧
    BandEstimate c.m I (EdgeTypes.derivatives P b hf)
      (periodTable β E a f g b y B false) (periodTable β E a f g b y B true)
      a (μ/4) κ C ∧
    Improves c a R (μ/4) β E f g A T₀ B₀ κ (coarse a μ H₀ D q.J L) D b (signedCut P)
      (periodTable β E a f g b y B false) (periodTable β E a f g b y B true) U ref

theorem trial_system
    (hg : 1 < a) (hr : Room X η L) (hμ : 0 < μ) (hsmall : μ ≤ η)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (hs : ∀ u d, signs P u d 0 = 1)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (hc : CutAssembly.selectedFamily P B d D₀ μ b hf)
    (hi : SignedEstimate P B b hf μ)
    (hA : 0 ≤ A) (hT : 0 ≤ T₀) (hB : 0 ≤ B₀) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ ρ H κ C : ℝ, 0 < ρ ∧ 0 < κ ∧ 0 < C ∧
      Domains a β E f g b (signedCut P) (signedPath P b hf) ρ H ∧
      ∀ H₀ ≥ 0, ∀ Λ ≥ 0, ∀ᶠ B' : ℝ in atTop,
        let J := activeRadius C H B'
        0 < J ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0, ν ≤ η ∧
          TrialBudget a μ L ρ C D H₀ Λ H B' J ν ∧
          ∀ (q : Passive.Constants) (K W : ℕ), ∀ κₜ > 0,
          ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ →
          (∀ᶠ R : ℝ in atTop, ∀ j, 𝒮 R (j+1) ≤ 2*𝒮 R j) →
          ∀ᶠ R : ℝ in atTop,
            TrialData X b hf R μ A T₀ ν D C L Λ κₜ H₀ B₀ κ q K W (𝒰 R) (𝒮 R) (ℋ R) := by
  obtain ⟨D,hD,κ₀,hκ₀,hsys⟩ := system_small hg hr hμ hsmall hf hs hb hc hA hT hB
  obtain ⟨ρ,H,κ,C,plan⟩ := active_plan hc hi hκ₀ L
  refine ⟨D,hD,ρ,H,κ,C,plan.neighborhood,plan.positive,plan.constant,plan.domains,?_⟩
  intro H₀ h₀ Λ hΛ
  filter_upwards [plan.budget hr.bound.le D H₀ Λ] with B' hB'
  intro J
  refine ⟨hB'.1,?_⟩
  filter_upwards [hB'.2,(gt_mem_nhds hr.positive).filter_mono nhdsWithin_le_nhds] with ν hu hν
  refine ⟨hν.le,hu,?_⟩
  intro q K W κₜ ht 𝒰 𝒮 ℋ h hS
  filter_upwards [hsys ν hu.inside hν.le H₀ h₀ q K W Λ hΛ κₜ ht h hS,plan.inverse h]
    with R hu' hi'
  refine ⟨hu'.1,?_⟩
  intro u hp M c ref
  obtain ⟨hreg,he,hm,himp⟩ := hu'.2 u hp M
  refine ⟨hreg,he,hm,hi' W u hp M,?_⟩
  intro ω δ ε z r hd hdef T' hclose
  exact himp ω δ ε z r hd hdef T' (relax_bands hclose plan.smaller)

end Kirchhoff.Unified.Stage
