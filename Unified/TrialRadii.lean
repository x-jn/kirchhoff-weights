module

public import Unified.TrialSystem
public import Unified.BootstrapArcs
public import Unified.InverseEarly
public import Unified.InverseAxis
public import Unified.InverseMixed
public import Unified.RestoreLaunch
public import Weights.PhaseBoundary

@[expose] public section

/-!
# Simultaneous choices for the signed correction

The defect estimate fixes the accuracy and inverse constants before
the size of the active box is chosen. Both the physical radius and
the parameter radius can then be reduced. Only the final scale
threshold depends on the chosen family of waits.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Filter
open scoped Topology

variable {p M K W : ℕ} [NeZero p]
    {a f g β E δ D₀ μ H T d ξ ρ m l K₀ ψ F₀ B₁ η J : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U τ : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {route : HalfStay.Route} {e : ℕ → ℕ}
    {S₀ H₁ : ℕ → ℝ}

structure Radii where
  ρ : ℝ
  H₂ : ℝ
  C : ℝ
  B₀ : ℝ
  B₁ : ℝ
  source : ℝ

structure Radii.Fits (r : Radii) (P : CutAssembly.System a f g β E y T₀)
    (b : Values p) (hf : ∀ i, (P i).b.frame = CutFrame.frame i)
    (μ L δ H T d ξ K₀ ψ D H₀ Λ J ν : ℝ) : Prop where
  positive : 0 < r.C
  radius : 0 < r.ρ
  budget : TrialBudget a μ L r.ρ r.C D H₀ Λ r.H₂ r.B₁ J ν
  small : r.B₀ ≤ r.B₁
  move : Arc.moveCost H T δ ξ * (energyCap a H₀ μ + 1) ≤ r.B₁
  domains : Domains a β E f g b (signedCut P) (signedPath P b hf) r.ρ r.H₂
  sources : Clock.Sources P b hf r.source
  uniform : Arc.Uniform β E H T δ ξ d δ K₀ r.B₀ ψ
  room : (β+3)*ψ ≤ r.source
  precision : Arc.Precision β E H T δ ξ r.B₀ ψ (reserve r.ρ r.H₂ J)

structure Radii.Works (r : Radii) (X : Four n P) (b : Values p)
    (hf : ∀ i, (P i).b.frame = CutFrame.frame i)
    (R μ A T ν D L Λ κₜ H₀ κ ψ : ℝ)
    (q : Passive.Constants) (K W : ℕ) (U S₀ H₁ : ℕ → ℝ) : Prop where
  data : TrialData X b hf R μ A T ν D r.C L Λ κₜ H₀ r.B₀ κ q K W U S₀ H₁
  launch : LaunchScale a R μ L ψ ν D H₀ q.J U S₀ H₁
  early : Early a R μ r.ρ D r.H₂ q.J U H₁
  angle : AngleReady a R (μ/4) U S₀ H₁ K W (q.C*q.F) q.B q.c
    (Weights.Phase.boundaryCost q.B q.c μ (μ/4) (q.C*q.F)) 1

theorem correction_radii
    (hg : 1 < a) (hr : Room X η L) (hμ : 0 < μ) (hsmall : μ ≤ η)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (hs : ∀ u d, signs P u d 0 = 1)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hi : SignedEstimate P B b hf μ)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hβ : β < H) (hE : 0 ≤ E) (hEH : E < H)
    (hδ : 0 < δ) (hξ : 0 < ξ) (hd : 0 < d) (hK : 1 ≤ K₀) :
    ∃ D ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ H₀ ≥ 0, ∀ Λ ≥ 0, ∃ J > (0:ℝ),
      ∀ᶠ ψ in 𝓝[>] (0:ℝ), 0 < ψ ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ν ≤ η ∧
        ∃ r : Radii, r.Fits P b hf μ L δ H T d ξ K₀ ψ D H₀ Λ J ν ∧
          ∀ (q : Passive.Constants), q.J = J → ∀ (K W : ℕ), ∀ κₜ > 0,
          ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ →
          (∀ᶠ R : ℝ in atTop, ∀ j, 𝒮 R (j+1) ≤ 2*𝒮 R j) →
          ∀ᶠ R : ℝ in atTop,
            r.Works X b hf R μ A T ν D L Λ κₜ H₀ κ ψ q K W (𝒰 R) (𝒮 R) (ℋ R) := by
  obtain ⟨B₀,hB₀,ρ,hρ,hsrc,ψ₀,hψ₀,harc⟩ :=
    Clock.uniform_arcs hc hβ hE hEH hδ hξ hd hδ hK T
  obtain ⟨D,hD,ρ₁,H₂,κ,C,hρ₁,hκ,hC,hdom,hset⟩ :=
    trial_system hg hr hμ hsmall hf hs hb hc hi hA hT (zero_le_one.trans hB₀)
  refine ⟨D,hD,κ,hκ,?_⟩
  intro H₀ h₀ Λ hΛ
  obtain ⟨B₁,⟨hJ,hsys⟩,hB,hm⟩ :=
    ((hset H₀ h₀ Λ hΛ).and ((eventually_ge_atTop B₀).and
      (eventually_ge_atTop (Arc.moveCost H T δ ξ * (energyCap a H₀ μ + 1))))).exists
  let J := activeRadius C H₂ B₁
  have ho : 1 ≤ H₂ := hsys.exists.choose_spec.2.1.one
  have hres : 0 < reserve ρ₁ H₂ J := reserve_pos hρ₁ ho hJ
  refine ⟨J,hJ,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (ge_mem_nhds hψ₀).filter_mono nhdsWithin_le_nhds,
    (Arc.precision_small β E H T δ ξ B₀ hres).filter_mono nhdsWithin_le_nhds]
      with ψ hψ hψ' hprec
  refine ⟨hψ,?_⟩
  obtain ⟨hu,hsource⟩ := harc ψ ⟨hψ,hψ'⟩
  filter_upwards [hsys,launch_scales hμ hψ hr.bound.le a] with ν hn hl
  let r : Radii := ⟨ρ₁,H₂,C,B₀,B₁,ρ⟩
  refine ⟨hn.1,r,⟨hC,hρ₁,hn.2.1,hB,hm,hdom,hsrc,hu,hsource,hprec⟩,?_⟩
  intro q hj K W κₜ hκₜ 𝒰 𝒮 ℋ h hS
  have hbudget : TrialBudget a μ L ρ₁ C D H₀ Λ H₂ B₁ q.J ν := by
    rw [hj]
    exact hn.2.1
  filter_upwards [hn.2.2 q K W κₜ hκₜ h hS,hl D H₀ q.J h,hbudget.early hρ₁ h hμ,
    h.angles (show 0 < μ/4 by positivity) K W (q.C*q.F) q.B q.c
      (Weights.Phase.boundaryCost q.B q.c μ (μ/4) (q.C*q.F)) zero_lt_one]
    with R hd hl he ha
  exact ⟨hd,hl,he,ha⟩

end Kirchhoff.Unified.Stage
