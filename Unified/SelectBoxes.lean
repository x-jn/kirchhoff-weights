module

public import Unified.SelectSetup
public import Unified.SelectChain
public import Unified.ForecastBox

@[expose] public section

/-!
# The common threshold with all modal boxes

The damping envelope and scale family are fixed before R₀. One and
the same threshold works for every displacement, including choices
that do not come from periodic factors. The estimates on the box
then require no control on the candidate transfer from the next stage.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Filter Set Metric
open Weights.CutReference (MovingMarks Four Room)
open Weights.Coupled Weights.Phase
open Damping.Transfer (slowThreshold)

variable {w : AllRows} {ε : ℝ} {D₀ : Paired w ε} {M : Marks w ε D₀.endpoints}
    {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}
    {m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T} {X : Four m P}
    {G : (M.B 0).Family} {Q : Set Physical} {lo hi μ ρ τ θ σ B W J L F : ℝ}
    {K p : ℕ} [NeZero p] {z : Param p}

def AllBoxes (a R β B F D : ℝ) (u : Values p) (γ : ℝ → ℝ) (V S H : ℕ → ℝ) : Prop :=
  ∀ ω : Label → ℝ, (∀ i, |ω i - R * Ω a 1 (18/5) u i| ≤ D) →
    ∀ M, Forecast.EdgeBox a R β B F (max (β⁻¹) (B^2)) V S H ω γ M

theorem ChainChoice.boxes
    (h : ChainChoice P X G Q lo hi μ K z) (H : Room X ρ τ)
    (hy : Icc lo hi ⊆ closedBall 1 (ρ/2)) (hθ : 0 < θ) (hμ : 0 < μ)
    (hσ : 0 < σ) (hB : Forecast.cap (dilation ε) (18/5) hi ≤ B)
    (hF : Forecast.reciprocal 1 lo ≤ F)
    (hW : Real.exp 1 ≤ W) (ha : dilation ε ≤ J) (hJ : J^2 ≤ W) (hL : 0 ≤ L)
    (hK : B * (dilation ε)⁻¹ ^ K ≤ slowThreshold W) :
    ∃ b : Levels, ∃ δ ν : ℝ, 0 < δ ∧ 0 < ν ∧ ν ≤ σ ∧
      ∀ (D Z Y : ℝ) (q : Stage.Passive.Constants), 0 ≤ D → 0 ≤ Z → 0 ≤ Y →
      ∀ (γ : ℝ → ℝ) (𝒱 𝒮 ℋ : ℝ → ℕ → ℝ), Stage.Family (dilation ε) 𝒱 𝒮 ℋ →
      (∀ x ≥ 0, 0 ≤ γ x) →
      (∀ᶠ R : ℝ in atTop, ∀ j x, 0 ≤ x → x ≤ B * Damping.Waits.freq R (dilation ε) j →
        1 + γ x ≤ 𝒱 R j) →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
        Setup X K z b θ μ δ ν (μ/4) D Z R (𝒱 R) (𝒮 R) (ℋ R) B F W J L Y q
          (closedBall anchor σ) ρ τ ∧
        AllBoxes (dilation ε) R (1/2000) B F D (factors z) γ (𝒱 R) (𝒮 R) (ℋ R) := by
  obtain ⟨hr,b,hb⟩ := h.ready
  have hhi := h.chosen.low.trans (h.chosen.ratio.1.trans h.chosen.ratio.2)
  have hB₀ := zero_le_one.trans ((Forecast.cap_one h.chosen.grows
    (h.chosen.lower.trans h.chosen.ordered) hhi).trans hB)
  have hQ (x : Physical) (hx : ‖x-(1/2000,1001/2000)‖ ≤ σ) :
      x ∈ closedBall anchor σ := mem_closedBall.mpr ((dist_eq_norm ..).le.trans hx)
  obtain ⟨δ,ν,hδ,hν,hν',hs⟩ := hb.setup H h.chosen hy hθ hμ hr hσ hQ hW hB₀ ha hJ hL hK
  refine ⟨b,δ,ν,hδ,hν,hν',?_⟩
  intro D Z Y q hD hZ hY γ 𝒱 𝒮 ℋ hf hγ hU
  obtain ⟨R₁,h₁,hready⟩ := hs _ D Z Y F q rfl hD hZ hY 𝒱 𝒮 ℋ hf
  obtain ⟨R₂,h₂⟩ := eventually_atTop.1 (Forecast.edge_boxes h.chosen hf hγ hU hB hF hD)
  refine ⟨max R₁ R₂,h₁.trans_le (le_max_left ..),?_⟩
  intro R hR
  obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp hR
  refine ⟨hready R hr₁,?_⟩
  intro ω hω
  refine h₂ R hr₂ ω hω _ _ (by norm_num) (by norm_num) ?_ (le_max_right ..)
  exact le_trans (by norm_num : (1:ℝ) ≤ (1/2000:ℝ)⁻¹ * (1/2000))
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by norm_num))

end Kirchhoff.Unified.Select
