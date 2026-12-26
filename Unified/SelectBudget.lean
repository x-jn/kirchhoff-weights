module

public import Unified.SelectPreparation
public import Unified.SelectDirection

@[expose] public section

/-!
# Common tolerances for the two half-stays and all later corrections

All band parameters, including the score threshold, precede the
prediction tolerance. The latter can be kept inside any previously
chosen physical ball. The waiting family enters only after those
constants have been fixed.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Factors Cascade.PassiveRoute Weights.Phase Filter
open Forecast (Parameter)

/-- Stage-independent numerical choices. -/
structure Levels where
  radius : ℝ
  C : ℝ
  q : ℝ
  A : ℝ
  η : ℝ
  ξ : ℝ
  G : ℝ
  c : ℝ
  terminal : ℝ

def Levels.charges (b : Levels) (a R α : ℝ) (V S H : ℕ → ℝ) (K : ℕ) (Z : ℝ) :=
  Weights.Phase.budget a R α V S H K b.A b.terminal Z

variable {r : HalfStay.Route} {K p : ℕ} [NeZero p] {F G : Models} {q₀ : Parameter}
    {a f g θ μ δ ν α D Z R : ℝ} {z : Values p} {b : Levels} {V S H : ℕ → ℝ}

structure Supports (r : HalfStay.Route) (K : ℕ) (F G : Models) (q₀ : Parameter)
    (a f g : ℝ) (z : Values p) (b : Levels) : Prop where
  radius : 0 < b.radius
  upper : 0 < b.C
  ratio : 0 ≤ b.q
  decays : b.q < 1
  both : Both r K F G q₀ a f g z b.radius b.C b.q
  localBound : 1 ≤ b.A
  margin : 0 < b.η
  small : b.η < 1
  entry : 0 < b.ξ
  factor : 1 ≤ b.G
  gap : 0 < b.c
  terminal : 1 ≤ b.terminal
  ends : EndpointBounds r K b.terminal
  adjacent : Adjacent r K b.η
  later : ∀ θ μ : ℝ, 0 < θ → 0 < μ → PreparationRate r μ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ α D Z : ℝ, 0 < α → 0 ≤ D → 0 ≤ Z →
      ∀ (𝒱 𝒮 ℋ : ℝ → ℕ → ℝ), Stage.Family a 𝒱 𝒮 ℋ →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
        Ready r K F q₀ a f g z b.A b.η b.ξ R D b.C b.q b.G b.c θ μ δ α b.terminal Z
          (𝒱 R) (𝒮 R) (ℋ R)

theorem supports (hr : Prepared r K) (hK : 1 ≤ K)
    (h : ∃ d C q : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧ Both r K F G q₀ a f g z d C q) :
    ∃ b : Levels, Supports r K F G q₀ a f g z b := by
  obtain ⟨d,C,q,hd,hC,hq,hq',hb⟩ := h
  obtain ⟨A,η,ξ,N,c,Y,hA,hη,hη',hξ,hN,hc,hY,hend,hadj,h₁⟩ :=
    uniform (F := F) (q₀ := q₀) (z := z) (a := a) (f := f) (g := g) hr hK
      hd hC hq hq' (fun i m hm => (hb i m hm).1) hC.le hq hq'
  exact ⟨⟨d,C,q,A,η,ξ,N,c,Y⟩,hd,hC,hq,hq',hb,hA,hη,hη',hξ,hN,hc,hY,hend,hadj,h₁⟩

/-- All numerical estimates used by a single extension. -/
structure AtScale (r : HalfStay.Route) (K : ℕ) (F G : Models) (q₀ : Parameter)
    (a f g : ℝ) (z : Values p) (b : Levels) (θ μ δ ν α D Z R : ℝ)
    (V S H : ℕ → ℝ) : Prop where
  setup : Supports r K F G q₀ a f g z b
  tolerance : 0 < δ
  predict : 0 < ν
  within : ν ≤ b.radius
  accepted : ν ≤ b.ξ
  cost : b.C * (ν+ν) ≤ δ/2
  displacement : 0 ≤ D
  correction : 0 ≤ Z
  large : D/R ≤ ν
  ready : Ready r K F q₀ a f g z b.A b.η b.ξ R D b.C b.q b.G b.c θ μ δ α b.terminal Z V S H
  drift : Budgeted (δ/4) (b.charges a R α V S H K Z)

/-- The full displacement allowance, waiting family and correction
cost are fixed before taking a scale threshold. -/
theorem Supports.family (h : Supports r K F G q₀ a f g z b) (hθ : 0 < θ) (hμ : 0 < μ)
    (hr : PreparationRate r μ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ ν : ℝ, 0 < δ ∧ 0 < ν ∧ ν ≤ ρ ∧
      ∀ α D Z : ℝ, 0 < α → 0 ≤ D → 0 ≤ Z →
      ∀ (𝒱 𝒮 ℋ : ℝ → ℕ → ℝ), Stage.Family a 𝒱 𝒮 ℋ →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
        AtScale r K F G q₀ a f g z b θ μ δ ν α D Z R (𝒱 R) (𝒮 R) (ℋ R) := by
  obtain ⟨δ,hδ,hafter⟩ := h.later θ μ hθ hμ hr
  have hc := h.upper
  let ν := min (min ρ b.radius) (min b.ξ ((δ/2)/(2*b.C)))
  have hν : 0 < ν := lt_min (lt_min hρ h.radius) (lt_min h.entry (by positivity))
  have hu : ν ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hd : ν ≤ b.radius := (min_le_left _ _).trans (min_le_right _ _)
  have hx : ν ≤ b.ξ := (min_le_right _ _).trans (min_le_left _ _)
  have hsmall : b.C * (ν+ν) ≤ δ/2 := by
    rw [← two_mul,← mul_assoc,mul_comm b.C]
    exact (le_div_iff₀' (by positivity : 0 < 2*b.C)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ,ν,hδ,hν,hu,?_⟩
  intro α D Z hα hD hZ 𝒱 𝒮 ℋ hf
  obtain ⟨R₁,h₁,hready⟩ := hafter α D Z hα hD hZ 𝒱 𝒮 ℋ hf
  obtain ⟨R₂,h₂⟩ := eventually_atTop.1
    (stage_budget hf hα K b.A b.terminal hZ (by positivity : 0 < δ/4))
  refine ⟨max R₁ (max R₂ (D/ν)),h₁.trans_le (le_max_left ..),?_⟩
  intro R hR
  obtain ⟨hR',hs⟩ := max_le_iff.mp hR
  obtain ⟨ht,hv⟩ := max_le_iff.mp hs
  have hz : D/R ≤ ν := (div_le_iff₀ (h₁.trans_le hR')).mpr
    (((div_le_iff₀ hν).mp hv).trans_eq (mul_comm R ν))
  exact ⟨h,hδ,hν,hd,hx,hsmall,hD,hZ,hz,hready R hR',h₂ R ht⟩

theorem AtScale.half (h : AtScale r K F G q₀ a f g z b θ μ δ ν α D Z R V S H) :
    Budgeted (δ/2) (b.charges a R α V S H K Z) :=
  ⟨h.drift.1,h.drift.2.1,h.drift.2.2.trans (by linarith [h.tolerance])⟩

end Kirchhoff.Unified.Select
