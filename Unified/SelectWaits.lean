module

public import Unified.SelectBoxes
public import Unified.FactorsSchedule

@[expose] public section

/-!
# The thresholds on the waiting family from the integral criterion

The cap A here is precisely the one used to define the short and
long schedules. Even the width condition is the slow part of the
single remote-frequency width bound. No new cap has to be chosen.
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
    {G : (M.B 0).Family} {Q : Set Physical} {lo hi μ ρ τ θ σ A W J F : ℝ}
    {K p k : ℕ} [NeZero p] {z : Param p} {γ φ : ℝ → ℝ}

theorem WindowBounds.all_boxes {a : ℝ} {σ' : Type*} {L : PassiveRoute.Family σ'}
    (h : WindowBounds γ φ a 1 (18/5) lo hi A F k)
    (hz : Chosen L a 1 (18/5) lo hi K z) (D : ℝ) :
    ∀ᶠ R : ℝ in atTop, AllBoxes a R (1/2000) A F D (factors z) γ
      (ups γ R a A) (short γ R a A) (long γ φ (tail γ φ) R a A k) := by
  filter_upwards [h D] with R hR ω hω n
  have hb := hR.2 p _ hz.box_mem ω ω hω (fun i => by rw [sub_self,abs_zero];exact zero_le_one)
  let C := max (1/2000 : ℝ)⁻¹ (A^2)
  have hc : 1 ≤ C * (1/2000) := le_trans
    (by norm_num : (1:ℝ) ≤ (1/2000:ℝ)⁻¹ * (1/2000))
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by norm_num))
  exact (hb.2.2 _ C (by norm_num) (by norm_num) hc (le_max_right ..)).boxes (n+1) n

theorem Supports.waits {r ϑ : ℝ} {b : Levels}
    (hb : Supports (itinerary P (factors z)) K (models X) (targetModels X)
      (1/2000,1001/2000) (dilation ε) 1 (18/5) (factors z) b)
    (hz : Chosen (piecesOf P) (dilation ε) 1 (18/5) lo hi K z)
    (hr : PreparationRate (itinerary P (factors z)) μ) (H : Room X ρ τ)
    (hy : Icc lo hi ⊆ closedBall 1 (ρ/2)) (hθ : 0 < θ) (hμ : 0 < μ)
    (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hA : 1 ≤ A) (hW : Real.exp 1 ≤ W)
    (ha : dilation ε ≤ J) (hJ : J^2 ≤ W)
    (hK : Damping.Transfer.Width (dilation ε) F⁻¹ (max A F) W r ϑ (μ/4) K)
    (had : Admissible γ φ (dilation ε) A ϑ k)
    (hw : WindowBounds γ φ (dilation ε) 1 (18/5) lo hi A F k) :
    ∃ δ ν : ℝ, 0 < δ ∧ 0 < ν ∧ ν ≤ σ ∧
      ∀ (D Z Y : ℝ) (q : Stage.Passive.Constants), 0 ≤ D → 0 ≤ Z → 0 ≤ Y →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
        let a := dilation ε
        let V := ups γ R a A
        let S := short γ R a A
        let T := long γ φ (tail γ φ) R a A k
        Setup X K z b θ μ δ ν (μ/4) D Z R V S T A F W J J Y q (closedBall anchor ρ) ρ τ ∧
        AllBoxes a R (1/2000) A F D (factors z) γ V S T := by
  have hQ (x : Physical) (hx : ‖x-(1/2000,1001/2000)‖ ≤ σ) :
      x ∈ closedBall anchor ρ := mem_closedBall.mpr ((dist_eq_norm ..).le.trans (hx.trans hσρ))
  have h₀ := zero_lt_one.trans hz.grows
  have hs := (mul_le_mul_of_nonneg_right (le_max_left A F)
    (pow_nonneg (inv_nonneg.mpr h₀.le) K)).trans hK.slow_only
  obtain ⟨δ,ν,hδ,hν,hν',hl⟩ := hb.setup H hz hy hθ hμ hr hσ hQ hW
    (zero_le_one.trans hA) ha hJ (h₀.le.trans ha) hs
  refine ⟨δ,ν,hδ,hν,hν',?_⟩
  intro D Z Y q hD hZ hY
  obtain ⟨R₁,h₁,hready⟩ := hl _ D Z Y F q rfl hD hZ hY _ _ _
    (Stage.Family.of_admissible hz.grows had)
  obtain ⟨R₂,h₂⟩ := eventually_atTop.1 (hw.all_boxes hz D)
  exact ⟨max R₁ R₂,h₁.trans_le (le_max_left ..),fun R hR =>
    ⟨hready R ((le_max_left ..).trans hR),h₂ R ((le_max_right ..).trans hR)⟩⟩

end Kirchhoff.Unified.Select
