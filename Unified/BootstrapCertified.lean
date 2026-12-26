module

public import Unified.BootstrapPhysical
public import Unified.InverseReference
public import Kirchhoff.Cascade.FarFamily

@[expose] public section

/-!
# A priori radius for the physical signed table

The selected cuts fix the rate and inverse. The bound C is fixed before
the proposed radius D and before the threshold for the chosen family.
For every admissible clock above this threshold the reference is the
canonical continuation at the selected factors.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.UniformInverse Cascade.EdgeTypes Cascade.Factors
open Cascade.MarkTemplates Weights.Inverse Weights.CutReference
open Restore Metric Filter

variable {p M : ℕ} [NeZero p] {a f g β E η L A T₀ B₀ d D₀ μ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P} {b : Values p} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem certified_all
    (hg : 1 < a) (hr : Room X η L) (hμ : 0 < μ) (hsmall : μ ≤ η)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (hs : ∀ u d, signs P u d 0 = 1)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (hc : CutAssembly.selectedFamily P B d D₀ μ b hf)
    (hA : 0 ≤ A) (hT : 0 ≤ T₀) (hB : 0 ≤ B₀) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ → ∀ W : ℕ,
      ∀ D ≥ C, ∀ᶠ R : ℝ in atTop,
        ∀ u : ℕ → ℕ, Allowed (𝒮 R) (ℋ R) W u → ∀ M : ℕ,
          let c : Clock Bool p (M+1) := ⟨tags (signs P), 𝒮 R, ℋ R, u⟩
          Improves c a R (μ/4) β E f g A T₀ B₀ κ D C b (signedCut P)
            (periodTable β E a f g b y B false) (periodTable β E a f g b y B true)
            (𝒰 R) (signedTable c.m b X hf) := by
  have ha := zero_lt_one.trans hg
  have hβ := hr.positive.trans hr.beta
  have hα : 0 < μ/4 := by positivity
  obtain ⟨κ,hκ,C,hC,hi⟩ := selected_all Label hg.le hμ hc hβ.le hr.bound.le hB
    (add_nonneg hβ.le zero_le_one) (costFactor_nonneg ha hβ hA hT E)
    hr.positive (variation a β E A T₀)
  refine ⟨κ,hκ,C,hC,?_⟩
  intro 𝒰 𝒮 ℋ h W D hD
  filter_upwards [hi h W D hD,physical_scales h hα hβ hA hT hr.positive E W] with R hu hR u hp M
  intro c
  obtain ⟨hreg,hext,hmark⟩ := signed_estimates (L := c.m) hr ha hf hb hs
    (fun _ => rfl) (show μ/4 ≤ η by linarith)
  refine reduces hR hp (hmark.weaken hr.bound.le hμ.le hsmall) hreg
    (hext.weaken hr.bound.le le_rfl hsmall) ?_ (hu u hp M _)
  intro ε z r hq hdef
  exact signed_stops hr ha hf hb hq hdef

theorem certified
    (h : Family a 𝒰 𝒮 ℋ) (hr : Room X η L) (hμ : 0 < μ) (hsmall : μ ≤ η)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (hs : ∀ u d, signs P u d 0 = 1)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (hc : CutAssembly.selectedFamily P B d D₀ μ b hf)
    (hA : 0 ≤ A) (hT : 0 ≤ T₀) (hB : 0 ≤ B₀) (W : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ D ≥ C, ∀ᶠ R : ℝ in atTop,
        ∀ u : ℕ → ℕ, Allowed (𝒮 R) (ℋ R) W u → ∀ M : ℕ,
          let c : Clock Bool p (M+1) := ⟨tags (signs P), 𝒮 R, ℋ R, u⟩
          Improves c a R (μ/4) β E f g A T₀ B₀ κ D C b (signedCut P)
            (periodTable β E a f g b y B false) (periodTable β E a f g b y B true)
            (𝒰 R) (signedTable c.m b X hf) := by
  obtain ⟨κ,hκ,C,hC,hi⟩ := certified_all h.growth hr hμ hsmall hf hs hb hc hA hT hB
  exact ⟨κ,hκ,C,hC,hi h W⟩

end Kirchhoff.Unified.Stage.Bootstrap
