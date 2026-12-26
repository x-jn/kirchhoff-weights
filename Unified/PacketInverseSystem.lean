module

public import Unified.TrialSystem

@[expose] public section

/-!
# Selecting a prescribed accuracy floor and an angle ceiling

The packet estimate and the scalar inverse use one trial box.
The absolute thresholds in the first are fixed before selecting
the model accuracy in the second.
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

set_option maxHeartbeats 650000 in
theorem packet_trial_system
    (hg : 1 < a) (hr : Room X η L) (hμ : 0 < μ) (hsmall : μ ≤ η)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (hs : ∀ u d, signs P u d 0 = 1)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (hc : CutAssembly.selectedFamily P B d D₀ μ b hf)
    (hi : SignedEstimate P B b hf μ)
    (hA : 0 ≤ A) (hT : 0 ≤ T₀) (hB : 0 ≤ B₀) (D₁ κ₁ : ℝ) (hκ₁ : 0 < κ₁) :
    ∃ D : ℝ, 1 ≤ D ∧ D₁ ≤ D ∧ ∃ ρ H κ C : ℝ, κ ≤ κ₁ ∧ 0 < ρ ∧ 0 < κ ∧ 0 < C ∧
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
  obtain ⟨κ₀,hκ₀,C₀,hC₀,hi₀⟩ := certified_all hg hr hμ hsmall hf hs hb hc hA hT hB
  let D := max C₀ D₁
  have hD : 1 ≤ D := hC₀.trans (le_max_left ..)
  obtain ⟨ρ,H,κ,C,plan⟩ := active_plan hc hi (lt_min hκ₀ hκ₁) L
  refine ⟨D,hD,le_max_right ..,ρ,H,κ,C,plan.smaller.trans (min_le_right ..),
    plan.neighborhood,plan.positive,plan.constant,plan.domains,?_⟩
  intro H₀ h₀ Λ hΛ
  filter_upwards [plan.budget hr.bound.le D H₀ Λ] with B' hB'
  intro J
  refine ⟨hB'.1,?_⟩
  filter_upwards [hB'.2,(gt_mem_nhds hr.positive).filter_mono nhdsWithin_le_nhds] with ν hu hν
  refine ⟨hν.le,hu,?_⟩
  intro q K W κₜ ht 𝒰 𝒮 ℋ h hS
  have ha := zero_lt_one.trans hg
  have hβ := hr.positive.trans hr.beta
  have hD' : C₀ ≤ coarse a μ H₀ D q.J L :=
    (le_max_left C₀ D₁).trans (coarse_ge ha hμ h₀ q.hJ hr.bound.le D)
  have hsub : closedBall (β,E) ν ⊆ closedBall (β,E) η := closedBall_subset_closedBall hν.le
  filter_upwards [thresholds h hS hμ hβ hA hT hu.inside (hν.le.trans hr.small.le)
    (zero_le_one.trans hD) hr.bound.le hΛ ht h₀ E q K W,hi₀ h W _ hD',plan.inverse h]
    with R hu' him hi'
  refine ⟨hu',?_⟩
  intro u hp M c ref
  obtain ⟨hreg,hext,hmark⟩ := signed_estimates (L := c.m) hr ha hf hb hs
    (fun _ => rfl) (show μ/4 ≤ η by linarith)
  have he := hext.weaken hr.bound.le le_rfl hsmall
  have hm := hmark.weaken hr.bound.le hμ.le hsmall
  refine ⟨fun e i j x hx y hy => hreg e i j x (hsub hx) y (hsub hy),
    fun e i j hj x hx => he e i j hj x (hsub hx),
    fun e f he x hx => hm e f he x (hsub hx),hi' W u hp M,?_⟩
  intro ω δ ε z r hd hdef T' hclose hfix hon hy
  exact (him u hp M ω δ ε z r hd hdef T' (relax_bands hclose
    (plan.smaller.trans (min_le_left ..))) hfix hon hy).mono
      (hu'.base.pure_itinerary hu'.base.rate c.fits) (le_max_left ..)

end Kirchhoff.Unified.Stage
