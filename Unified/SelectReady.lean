module

public import Unified.SelectKnown
public import Unified.SelectWaits

@[expose] public section

/-!
# Numerical choices and the usable selection on every large scale

The band constants are fixed before the desired line tolerance. The
parameter neighborhood can be made arbitrarily small afterwards. The
displacement, charging constants and bounds from remote modes are then
allowed as inputs to the single scale threshold.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Filter Set Metric
open Weights.CutReference (MovingMarks Four Room)
open Weights.Coupled Weights.Phase
open Damping.Waits (Admissible ups short long tail)

variable {w : AllRows} {ε : ℝ} {D₀ : Paired w ε} {M : Marks w ε D₀.endpoints}
    {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}
    {m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T} {X : Four m P}
    {G : (M.B 0).Family} {Q : Set Physical} {lo hi μ ρ τ ϑ A W J F : ℝ}
    {K p k : ℕ} [NeZero p] {z : Param p} {γ φ : ℝ → ℝ}

def Usable (X : Four m P) (K : ℕ) (z : Param p) (γ φ : ℝ → ℝ)
    (A F W J μ ρ τ : ℝ) (k : ℕ) : Prop :=
  let a := dilation ε
  let r := itinerary P (factors z)
  ∃ b : Levels, Supports r K (models X) (targetModels X) (1/2000,1001/2000)
    a 1 (18/5) (factors z) b ∧
    ∀ θ σ : ℝ, 0 < θ → 0 < σ →
    ∃ δ ν : ℝ, 0 < δ ∧ 0 < ν ∧ ν ≤ σ ∧
    ∀ (D Z Y : ℝ) (q : Stage.Passive.Constants), 0 ≤ D → 0 ≤ Z → 0 ≤ Y →
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      Known X K z b θ μ δ ν (μ/4) D Z R
        (ups γ R a A) (short γ R a A) (long γ φ (tail γ φ) R a A k)
        A F W J Y q ρ τ γ

theorem ChainChoice.usable {r : ℝ}
    (h : ChainChoice P X G Q lo hi μ K z) (H : Room X ρ τ)
    (hy : Icc lo hi ⊆ closedBall 1 (ρ/2)) (hμ : 0 < μ) (hA : 1 ≤ A)
    (hm : Measured m (dilation ε) 1 (18/5) ρ J)
    (hW : Real.exp 1 ≤ W) (ha : dilation ε ≤ J) (hJ : J^2 ≤ W)
    (hK : Damping.Transfer.Width (dilation ε) F⁻¹ (max A F) W r ϑ (μ/4) K)
    (had : Admissible γ φ (dilation ε) A ϑ k)
    (hw : WindowBounds γ φ (dilation ε) 1 (18/5) lo hi A F k) :
    Usable X K z γ φ A F W J μ ρ τ k := by
  obtain ⟨hr,b,hb⟩ := h.ready
  refine ⟨b,hb,?_⟩
  intro θ σ hθ hσ
  obtain ⟨δ,ν,hδ,hν,hsmall,hh⟩ := hb.waits h.chosen hr H hy hθ hμ
    (lt_min hσ H.positive) (min_le_right ..) hA hW ha hJ hK had hw
  refine ⟨δ,ν,hδ,hν,hsmall.trans (min_le_left ..),?_⟩
  intro D Z Y q hD hZ hY
  obtain ⟨R₀,h₀,h₁⟩ := hh D Z Y q hD hZ hY
  refine ⟨R₀,h₀,?_⟩
  intro R hR
  obtain ⟨hs,hbox⟩ := h₁ R hR
  exact ⟨hs,hm,hbox⟩

end Kirchhoff.Unified.Select
