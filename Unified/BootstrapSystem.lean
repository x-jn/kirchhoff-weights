module

public import Unified.BootstrapCertified
public import Unified.BootstrapThreshold

@[expose] public section

/-!
# A common threshold for the physical signed stage

The line tolerance and improved radius are fixed before the calendar
family, energy cap, trial box, band, window and tame tolerance. No
constant in the conclusion is chosen separately at each stage.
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

theorem system
    (hg : 1 < a) (hr : Room X η L) (hμ : 0 < μ) (hsmall : μ ≤ η)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (hs : ∀ u d, signs P u d 0 = 1)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (hc : CutAssembly.selectedFamily P B d D₀ μ b hf)
    (hA : 0 ≤ A) (hT : 0 ≤ T₀) (hB : 0 ≤ B₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ H₀ ≥ 0, ∀ (q : Passive.Constants) (K W : ℕ), ∀ Λ ≥ 0, ∀ κₜ > 0,
      ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ →
      (∀ᶠ R : ℝ in atTop, ∀ j, 𝒮 R (j+1) ≤ 2*𝒮 R j) →
      ∀ᶠ R : ℝ in atTop,
        Threshold a R (μ/4) μ β E A T₀ η C L Λ κₜ H₀ q K W (𝒰 R) (𝒮 R) (ℋ R) ∧
        ∀ u : ℕ → ℕ, Allowed (𝒮 R) (ℋ R) W u → ∀ M : ℕ,
          let c : Clock Bool p (M+1) := ⟨tags (signs P), 𝒮 R, ℋ R, u⟩
          let ref := signedTable c.m b X hf
          Regular ref I (μ/4) L (closedBall (β,E) η) ∧
          ExternalSize ref I μ L (closedBall (β,E) η) ∧
          CommonMark ref I μ L (closedBall (β,E) η) ∧
          Improves c a R (μ/4) β E f g A T₀ B₀ κ (coarse a μ H₀ C q.J L) C b (signedCut P)
            (periodTable β E a f g b y B false) (periodTable β E a f g b y B true)
            (𝒰 R) ref := by
  obtain ⟨κ,hκ,C,hC,hi⟩ := certified_all hg hr hμ hsmall hf hs hb hc hA hT hB
  refine ⟨C,hC,κ,hκ,?_⟩
  intro H₀ hH q K W Λ hΛ κₜ ht 𝒰 𝒮 ℋ h hS
  have ha := zero_lt_one.trans hg
  have hβ := hr.positive.trans hr.beta
  have hD := coarse_ge ha hμ hH q.hJ hr.bound.le C
  filter_upwards [thresholds h hS hμ hβ hA hT hr.positive hr.small.le (zero_le_one.trans hC)
    hr.bound.le hΛ ht hH E q K W,hi h W _ hD] with R hR hu
  refine ⟨hR,?_⟩
  intro u hp M c ref
  obtain ⟨hreg,hext,hmark⟩ := signed_estimates (L := c.m) hr ha hf hb hs
    (fun _ => rfl) (show μ/4 ≤ η by linarith)
  exact ⟨hreg,hext.weaken hr.bound.le le_rfl hsmall,hmark.weaken hr.bound.le hμ.le hsmall,hu u hp M⟩

end Kirchhoff.Unified.Stage.Bootstrap
