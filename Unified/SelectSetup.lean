module

public import Unified.SelectHorizon
public import Unified.SelectIncoming

@[expose] public section

/-!
# Scale of the physical selection problem

The chart is common to all edges, including the two readings at a
change of time units. The scale threshold accommodates arbitrary
displacements of bounded size at every label.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.MarkTemplates Cascade.Factors Weights.CutReference
open Weights.Coupled Weights.Phase Filter Set Metric Modal.Mark
open Forecast (Parameter)
open Damping.Transfer (slowThreshold)

variable {a f g β E R ρ τ lo hi σ θ μ B W J L : ℝ} {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K : ℕ} [NeZero p] {z : Param p}
    {Q : Set Parameter} {b : Levels}

structure Setup (X : Four m P) (K : ℕ) (z : Param p)
    (b : Levels) (θ μ δ ν α D Z R : ℝ) (𝒱 S H : ℕ → ℝ)
    (B F W J L Y : ℝ) (q : Stage.Passive.Constants)
    (Q : Set Parameter) (ρ τ : ℝ) : Prop where
  room : Room X ρ τ
  near : ν ≤ ρ
  fpos : 0 < f
  ordered : f < g
  ready : AtScale (itinerary P (factors z)) K (models X) (targetModels X)
    (β,E) a f g (factors z) b θ μ δ ν α D Z R 𝒱 S H
  forecast : CanPredict a R α β E B F W J L Y ν q Q K 𝒱 S H
  quad : ∀ w : Label → ℝ, (∀ i, |w i - R * Ω a f g (factors z) i| ≤ D) →
    ∀ M, actualQuad a f g w R M ∈ closedBall (1 : Profile.Quad) ρ

theorem Supports.setup
    (h : Supports (itinerary P (factors z)) K (models X) (targetModels X)
      (β,E) a f g (factors z) b)
    (H : Room X ρ τ) (hz : Chosen (piecesOf P) a f g lo hi K z)
    (hs : Icc lo hi ⊆ closedBall 1 (ρ/2))
    (hθ : 0 < θ) (hμ : 0 < μ) (hr : PreparationRate (itinerary P (factors z)) μ)
    (hσ : 0 < σ) (hQ : ∀ x, ‖x-(β,E)‖ ≤ σ → x ∈ Q)
    (hW : Real.exp 1 ≤ W) (hB : 0 ≤ B) (ha : a ≤ J) (hJ : J^2 ≤ W) (hL : 0 ≤ L)
    (hK : B * a⁻¹ ^ K ≤ slowThreshold W) :
    ∃ δ ν : ℝ, 0 < δ ∧ 0 < ν ∧ ν ≤ σ ∧
      ∀ (α D Z Y F : ℝ) (q : Stage.Passive.Constants), α = μ/4 → 0 ≤ D → 0 ≤ Z → 0 ≤ Y →
      ∀ (𝒱 𝒮 ℋ : ℝ → ℕ → ℝ), Stage.Family a 𝒱 𝒮 ℋ →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
        Setup X K z b θ μ δ ν α D Z R (𝒱 R) (𝒮 R) (ℋ R) B F W J L Y q Q ρ τ := by
  obtain ⟨δ,ν,hδ,hν,hν',hstable⟩ :=
    h.horizon hθ hμ hr (lt_min hσ H.positive) (fun x hx => hQ x (le_min_iff.mp hx).1)
      hW hB ha hJ hL hK
  refine ⟨δ,ν,hδ,hν,(le_min_iff.mp hν').1,?_⟩
  intro α D Z Y F q hα hD hZ hY 𝒱 𝒮 ℋ hf
  obtain ⟨R₁,h₁,hready⟩ := hstable α D Z Y F q hα hD hZ hY 𝒱 𝒮 ℋ hf
  obtain ⟨R₂,h₂⟩ := eventually_atTop.1 (actual_quad (D := D) hz H.positive hs)
  refine ⟨max R₁ R₂,h₁.trans_le (le_max_left ..),?_⟩
  intro R hR
  obtain ⟨hR₁,hR₂⟩ := max_le_iff.mp hR
  obtain ⟨hu,hv⟩ := hready R hR₁
  exact ⟨H,(le_min_iff.mp hν').2,hz.lower,hz.ordered,hu,hv,h₂ R hR₂⟩

end Kirchhoff.Unified.Select
