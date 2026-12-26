module

public import Unified.SelectBudget
public import Unified.ForecastStage

@[expose] public section

/-!
# Forecast and selection on the same waiting family

A common tolerance serves the marked neighborhood, the score choice
and both one-step estimates. The scale threshold is uniform in the
old state, the next stage and the displaced frequencies.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Factors Weights.Phase Filter
open Forecast (Parameter Orbit State)
open Damping.Transfer (slowThreshold)

def CanPredict (a R α β E B F W J L Y ν : ℝ) (q : Stage.Passive.Constants)
    (Q : Set Parameter) (K : ℕ) (V S H : ℕ → ℝ) : Prop :=
  ∀ {C : ℝ} {M : ℕ} {ω : Label → ℝ} {γ : ℝ → ℝ} {p : ℕ → ℕ} {loss : ℕ → ℝ}
    {t : State Label} {P P' : Parameter → Orbit Label},
    Forecast.Input q a R α β E Y V S H ω γ p K (width K) M loss t →
    Forecast.EdgeBox a R β B F C V S H ω γ M →
    Forecast.Marked P Q M J L → Forecast.Marked P' Q (M+1) J L →
    Forecast.Model a R α β E W (J*L) ν V S H ω γ K (width K) M Q P P' t

variable {r : HalfStay.Route} {K p : ℕ} [NeZero p] {F G : Models}
    {a f g θ μ β E ρ B W J L : ℝ} {z : Values p} {b : Levels} {Q : Set Parameter}

/-- All the margins precede the arbitrary waiting family. The ratio
μ/4 refers to the decay paid on one generation. -/
theorem Supports.horizon (h : Supports r K F G (β,E) a f g z b) (hθ : 0 < θ) (hμ : 0 < μ)
    (hr : PreparationRate r μ) (hρ : 0 < ρ) (hQ : ∀ x, ‖x-(β,E)‖ ≤ ρ → x ∈ Q)
    (hW : Real.exp 1 ≤ W) (hB : 0 ≤ B) (ha : a ≤ J) (hJ : J^2 ≤ W) (hL : 0 ≤ L)
    (hK : B * a⁻¹ ^ K ≤ slowThreshold W) :
    ∃ δ ν : ℝ, 0 < δ ∧ 0 < ν ∧ ν ≤ ρ ∧
      ∀ (α D Z Y X : ℝ) (q : Stage.Passive.Constants), α = μ/4 → 0 ≤ D → 0 ≤ Z → 0 ≤ Y →
      ∀ (𝒱 𝒮 ℋ : ℝ → ℕ → ℝ), Stage.Family a 𝒱 𝒮 ℋ →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
        AtScale r K F G (β,E) a f g z b θ μ δ ν α D Z R (𝒱 R) (𝒮 R) (ℋ R) ∧
        CanPredict a R α β E B X W J L Y ν q Q K (𝒱 R) (𝒮 R) (ℋ R) := by
  obtain ⟨δ,ν,hδ,hν,hν',hstable⟩ := h.family hθ hμ hr hρ
  refine ⟨δ,ν,hδ,hν,hν',?_⟩
  intro α D Z Y X q hα hD hZ hY 𝒱 𝒮 ℋ hf
  have hα' : 0 < α := hα.symm ▸ (show 0 < μ/4 by positivity)
  obtain ⟨R₁,h₁,hready⟩ := hstable α D Z hα' hD hZ 𝒱 𝒮 ℋ hf
  obtain ⟨R₂,h₂⟩ := eventually_atTop.1 (Forecast.model_size hf hμ hα q hW hB hY ha hJ hL
    hK (width K) hν β E X (fun x hx => hQ x (hx.trans hν')))
  exact ⟨max R₁ R₂,h₁.trans_le (le_max_left ..),fun R hR =>
    ⟨hready R (le_trans (le_max_left ..) hR),h₂ R (le_trans (le_max_right ..) hR)⟩⟩

end Kirchhoff.Unified.Select
