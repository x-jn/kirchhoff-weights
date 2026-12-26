module

public import Unified.TrialBudget
public import Weights.InverseCertified
public import Kirchhoff.Cascade.FarFamily

@[expose] public section

/-! # Joint constants for the inverse and the return domains -/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Filter
open Damping.Waits (incoming)
open scoped Topology

variable {p : ℕ} [NeZero p] {a f g β E d D₀ μ L κ₀ : ℝ}
    {B : Fin 4 → Return} {y : Key → Pair} {T : Key → ℝ}
    {P : CutAssembly.System a f g β E y T} {b : Values p}
    {hf : ∀ u, (P u).b.frame = CutFrame.frame u}

/-- All constants are valid for every wait family. Only the lower
bound on R has to be chosen anew. The band tolerance can also be
used for the estimate on the solution at the end of the step. -/
structure ActivePlan (P : CutAssembly.System a f g β E y T) (B : Fin 4 → Return)
    (b : Values p) (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (μ L κ₀ ρ H κ C : ℝ) : Prop where
  neighborhood : 0 < ρ
  lipschitz : L ≤ H-1
  positive : 0 < κ
  smaller : κ ≤ κ₀
  constant : 0 < C
  domains : Bootstrap.Domains a β E f g b (signedCut P) (signedPath P b hf) ρ H
  inverse : ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ →
    ∀ᶠ R : ℝ in atTop,
      ∀ (W : ℕ) (u : ℕ → ℕ), Allowed (𝒮 R) (ℋ R) W u → ∀ M : ℕ,
        let n := signedLayout p (tags (signs P)) (M+1) (𝒮 R) (ℋ R) u
        BandEstimate n I (EdgeTypes.derivatives P b hf)
          (periodTable β E a f g b y B false) (periodTable β E a f g b y B true)
          a (μ/4) κ C

theorem active_plan (hc : CutAssembly.selectedFamily P B d D₀ μ b hf)
    (hi : SignedEstimate P B b hf μ) (hκ : 0 < κ₀) (L : ℝ) :
    ∃ ρ H κ C : ℝ, ActivePlan P B b hf μ L κ₀ ρ H κ C := by
  obtain ⟨ρ,N,hr,_,hd⟩ := signed_domains hc
  obtain ⟨κ,hk,n,C,hC,hb⟩ := hi
  let H := max N (L+1)
  refine ⟨ρ,H,min κ κ₀,C,hr,?_,lt_min hk hκ,min_le_right ..,hC,?_,?_⟩
  · unfold H
    linarith only [le_max_right N (L+1)]
  · exact fun k i α => (hd k i α).mono le_rfl (le_max_left ..)
  intro 𝒰 𝒮 ℋ h
  filter_upwards [h.schedules,h.lower_zero.eventually (eventually_ge_atTop (n:ℝ))]
    with R hs hn W u hp M
  intro n'
  exact restrict_inverse (hb (M+1) (fun e => u e.val)
    (fun e => incoming (𝒮 R) (ℋ R) (e.val+1))
    (fun e => ⟨(hs.long_half hn _).trans (hp _).1,hs.long_half hn _⟩)) (min_le_left ..)

theorem ActivePlan.budget {ρ H κ C : ℝ}
    (h : ActivePlan P B b hf μ L κ₀ ρ H κ C) (hL : 0 ≤ L) (D A V : ℝ) :
    ∀ᶠ B' : ℝ in atTop,
      let J := activeRadius C H B'
      0 < J ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0, TrialBudget a μ L ρ C D A V H B' J ν := by
  have ho : 1 ≤ H := by linarith only [hL,h.lipschitz]
  filter_upwards [trial_budget h.neighborhood h.constant hL h.lipschitz a μ D A V,
    eventually_ge_atTop 0] with B' hb hB
  intro J
  have hj : 0 < J := activeRadius_pos h.constant ho hB
  have hr := scalarReserve_pos h.neighborhood ho hL hj
  refine ⟨hj,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with ν hν h₁ h₂
  exact hb.2 ν hν h₁.le h₂.le

end Kirchhoff.Unified.Stage
