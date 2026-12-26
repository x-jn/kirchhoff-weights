module

public import Damping.SpectralCertified
public import Unified.SelectReady

@[expose] public section

/-!
# Reading the common phase selection on the prescribed family

The uniform marking constant is chosen before the transfer width.
The radius used in the forecast can be fixed to one in the normalized
problem. The numerical threshold for R follows the clock constants.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Unified.Select
open Kirchhoff.Weights.Phase Kirchhoff.Weights.Coupled
open Damping.Waits (ups short long tail)
open Set Filter Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {Z N ρ μ : ℝ}
    {K p : ℕ} [NeZero p] {z : Param p}

theorem measured (s : Certified γ φ) :
    ∀ᶠ N : ℝ in atTop, s.a ≤ N ∧ Measured s.m s.a 1 (18/5) s.δ N :=
  (eventually_ge_atTop s.a).and
    (Kirchhoff.Unified.Select.measured s.room.toSectionRoom.toJointRoom
      (zero_lt_one.trans s.grows) (by norm_num) (by norm_num))

theorem Selected.usable (h : s.Selected μ K z)
    (hμ : 0 < μ) (hme : Measured s.m s.a 1 (18/5) s.δ N)
    (hZ : Real.exp 1 ≤ Z) (hN : s.a ≤ N) (hNZ : N^2 ≤ Z)
    (hK : s.Width Z ρ μ K) :
    Usable s.X K z γ φ s.A s.L Z N μ s.δ s.J s.k :=
  h.1.usable s.room.toSectionRoom.toJointRoom.toRoom
    (s.interval.trans (closedBall_subset_closedBall s.small.le))
    hμ s.cap hme hZ hN hNZ hK s.schedule s.windows

abbrev KnownAt (s : Certified γ φ) (Z N μ : ℝ) (K : ℕ) (z : Param p)
    (b : Levels) (θ δ ν B Y : ℝ) (q : Unified.Stage.Passive.Constants) (R : ℝ) :=
  Known s.X K z b θ μ δ ν (μ/4) 1 B R
    (ups γ R s.a s.A) (short γ R s.a s.A) (Damping.Waits.long γ φ (tail γ φ) R s.a s.A s.k)
    s.A s.L Z N Y q s.δ s.J γ

theorem Selected.known (h : s.Selected μ K z)
    (hμ : 0 < μ) (hme : Measured s.m s.a 1 (18/5) s.δ N)
    (hZ : Real.exp 1 ≤ Z) (hN : s.a ≤ N) (hNZ : N^2 ≤ Z)
    (hK : s.Width Z ρ μ K) :
    ∃ b : Levels, Supports (itinerary s.P (factors z)) K (models s.X) (targetModels s.X)
      (1/2000,1001/2000) s.a 1 (18/5) (factors z) b ∧
    ∀ θ σ : ℝ, 0 < θ → 0 < σ → ∃ δ ν : ℝ, 0 < δ ∧ 0 < ν ∧ ν ≤ σ ∧
      ∀ (B Y : ℝ) (q : Unified.Stage.Passive.Constants), 0 ≤ B → 0 ≤ Y →
        ∀ᶠ R : ℝ in atTop, s.KnownAt Z N μ K z b θ δ ν B Y q R := by
  obtain ⟨b,hb,hphase⟩ := h.usable hμ hme hZ hN hNZ hK
  refine ⟨b,hb,?_⟩
  intro θ σ hθ hσ
  obtain ⟨δ,ν,hδ,hν,hs,hh⟩ := hphase θ σ hθ hσ
  refine ⟨δ,ν,hδ,hν,hs,?_⟩
  intro B Y q hB hY
  obtain ⟨R₀,_,hr⟩ := hh 1 B Y q zero_le_one hB hY
  exact (eventually_ge_atTop R₀).mono fun R hR => hr R hR

end Damping.Clusters.Certified
