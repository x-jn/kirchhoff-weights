module

public import Damping.SpectralCertifiedReady

@[expose] public section

/-!
# Phase data before choosing a waiting family

Only the fixed geometry and the slow-frequency inequality are used
to choose the score margin and the tolerances. The radius threshold
for the scale is taken after the full family of waits and the error
constants. The damping law in the forecast can differ from the one
used when obtaining the geometric data.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Unified.Select
open Kirchhoff.Weights.Phase Kirchhoff.Weights.Coupled
open Filter Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {Z N ρ μ ϑ : ℝ}
    {K p : ℕ} [NeZero p] {z : Param p}

theorem Selected.known_of_boxes (h : s.Selected μ K z)
    (hμ : 0 < μ) (hme : Measured s.m s.a 1 (18/5) s.δ N)
    (hZ : Real.exp 1 ≤ Z) (hN : s.a ≤ N) (hNZ : N^2 ≤ Z)
    (hK : Transfer.Width s.a s.L⁻¹ (max s.A s.L) Z ρ ϑ (μ/4) K) :
    ∃ b : Levels, Supports (itinerary s.P (factors z)) K (models s.X) (targetModels s.X)
      (1/2000,1001/2000) s.a 1 (18/5) (factors z) b ∧
    ∀ θ σ : ℝ, 0 < θ → 0 < σ → ∃ δ ν : ℝ, 0 < δ ∧ 0 < ν ∧ ν ≤ σ ∧
      ∀ (D B Y : ℝ) (q : Unified.Stage.Passive.Constants), 0 ≤ D → 0 ≤ B → 0 ≤ Y →
      ∀ (g : ℝ → ℝ) (V S H : ℝ → ℕ → ℝ), Unified.Stage.Family s.a V S H →
        (∀ᶠ R : ℝ in atTop, AllBoxes s.a R (1/2000) s.A s.L D (factors z) g
          (V R) (S R) (H R)) →
        ∀ᶠ R : ℝ in atTop, Known s.X K z b θ μ δ ν (μ/4) D B R (V R) (S R) (H R)
          s.A s.L Z N Y q s.δ s.J g := by
  obtain ⟨hr,b,hb⟩ := h.1.ready
  refine ⟨b,hb,?_⟩
  intro θ σ hθ hσ
  have room := s.room.toSectionRoom.toJointRoom.toRoom
  have hQ (x : ℝ × ℝ) (hx : ‖x-(1/2000,1001/2000)‖ ≤ min σ s.δ) :
      x ∈ closedBall ((1/2000,1001/2000) : ℝ × ℝ) s.δ :=
    mem_closedBall.mpr ((dist_eq_norm ..).le.trans (hx.trans (min_le_right ..)))
  have ha := zero_lt_one.trans s.grows
  have hs := (mul_le_mul_of_nonneg_right (le_max_left s.A s.L)
    (pow_nonneg (inv_nonneg.mpr ha.le) K)).trans hK.slow_only
  obtain ⟨δ,ν,hδ,hν,hν',hh⟩ :=
    hb.setup room h.chosen (s.interval.trans (closedBall_subset_closedBall s.small.le))
      hθ hμ hr (lt_min hσ room.positive) hQ hZ (zero_le_one.trans s.cap)
      hN hNZ (ha.le.trans hN) hs
  refine ⟨δ,ν,hδ,hν,hν'.trans (min_le_left ..),?_⟩
  intro D B Y q hD hB hY g V S H wf hbox
  obtain ⟨R₀,_,hR₀⟩ := hh _ D B Y s.L q rfl hD hB hY V S H wf
  filter_upwards [eventually_ge_atTop R₀,hbox] with R hR hbR
  exact ⟨hR₀ R hR,hme,hbR⟩

end Damping.Clusters.Certified
