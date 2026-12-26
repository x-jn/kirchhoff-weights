module

public import Unified.BootstrapSystem

@[expose] public section

/-!
# Shrinking the trial neighborhood after choosing the a priori bound

The cut table is unchanged. The smaller radius can be chosen to fit
the actual gate, independently of the original reference neighborhood.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.UniformInverse Cascade.EdgeTypes Cascade.Factors
open Cascade.MarkTemplates Weights.Inverse Weights.CutReference
open Restore Metric Filter

variable {p : ℕ} [NeZero p] {a f g β E η L A T₀ B₀ d D₀ μ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P} {b : Values p}

theorem system_small
    (hg : 1 < a) (hr : Room X η L) (hμ : 0 < μ) (hsmall : μ ≤ η)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (hs : ∀ u d, signs P u d 0 = 1)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (hc : CutAssembly.selectedFamily P B d D₀ μ b hf)
    (hA : 0 ≤ A) (hT : 0 ≤ T₀) (hB : 0 ≤ B₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ η →
      ∀ H₀ ≥ 0, ∀ (q : Passive.Constants) (K W : ℕ), ∀ Λ ≥ 0, ∀ κₜ > 0,
      ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ →
      (∀ᶠ R : ℝ in atTop, ∀ j, 𝒮 R (j+1) ≤ 2*𝒮 R j) →
      ∀ᶠ R : ℝ in atTop,
        Threshold a R (μ/4) μ β E A T₀ ν C L Λ κₜ H₀ q K W (𝒰 R) (𝒮 R) (ℋ R) ∧
        ∀ u : ℕ → ℕ, Allowed (𝒮 R) (ℋ R) W u → ∀ M : ℕ,
          let c : Clock Bool p (M+1) := ⟨tags (signs P), 𝒮 R, ℋ R, u⟩
          let ref := signedTable c.m b X hf
          Regular ref I (μ/4) L (closedBall (β,E) ν) ∧
          ExternalSize ref I μ L (closedBall (β,E) ν) ∧
          CommonMark ref I μ L (closedBall (β,E) ν) ∧
          Improves c a R (μ/4) β E f g A T₀ B₀ κ (coarse a μ H₀ C q.J L) C b (signedCut P)
            (periodTable β E a f g b y B false) (periodTable β E a f g b y B true)
            (𝒰 R) ref := by
  obtain ⟨C,hC,κ,hκ,hi⟩ := system hg hr hμ hsmall hf hs hb hc hA hT hB
  refine ⟨C,hC,κ,hκ,?_⟩
  intro ν hν hνη H₀ hH q K W Λ hΛ κₜ ht 𝒰 𝒮 ℋ h hS
  have hβ := hr.positive.trans hr.beta
  have hsub : closedBall (β,E) ν ⊆ closedBall (β,E) η := closedBall_subset_closedBall hνη
  filter_upwards [thresholds h hS hμ hβ hA hT hν (hνη.trans hr.small.le) (zero_le_one.trans hC)
    hr.bound.le hΛ ht hH E q K W,hi H₀ hH q K W Λ hΛ κₜ ht h hS] with R hR hu
  refine ⟨hR,?_⟩
  intro u hp M c ref
  obtain ⟨hreg,hext,hmark,him⟩ := hu.2 u hp M
  exact ⟨fun e i j x hx y hy => hreg e i j x (hsub hx) y (hsub hy),
    fun e i j hj x hx => hext e i j hj x (hsub hx),
    fun e f he x hx => hmark e f he x (hsub hx),him⟩

end Kirchhoff.Unified.Stage.Bootstrap
