module

public import Unified.WaitFirst
public import Unified.WaitSubsequent
public import Unified.WaitAllocate

@[expose] public section

/-! # Finite corrections for the certified four-link chain -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}

variable {γₐ : ℝ → ℝ} {Uₐ Sₐ Hₐ : ℕ → ℝ} {ϑₐ : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem Plan.Row.correct (h : u.Row R ϑₐ γₐ Uₐ Sₐ Hₐ) (ω : Label → ℝ)
    (hw : ∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) :
    u.RowCorrect R ω γₐ Uₐ Sₐ Hₐ := by
  intro M x hx _ _ hm
  cases M with
  | zero => exact h.first_correct hw x hm
  | succ m => exact h.subsequent_correct hw x hx hm

open Kirchhoff.Unified Filter

/-- The decay exponent is chosen before the waiting arrays. The width,
period and factors can depend on the upper exponent for short waits. -/
theorem general_solver (s : Certified γ φ) (hs : s.Available) :
    ∃ μ > (0 : ℝ), ∀ ϑ : ℝ, ϑ < 1 →
    ∃ (K p : ℕ) (_ : NeZero p) (z : Param p), s.Selected μ K z ∧
    ∃ d T : ℝ, 0 < d ∧ 0 < T ∧
    ∀ (g : ℝ → ℝ) (V S H : ℝ → ℕ → ℝ), Stage.WaitFamily s.a s.A ϑ g V S H →
      ∀ᶠ R : ℝ in atTop, Atomic.ArbitrarySolverAt s μ K z d T R g (V R) (S R) (H R) := by
  obtain ⟨c⟩ := s.clock_bounds
  obtain ⟨b⟩ := band_bounds c
  obtain ⟨μ,hμ,hchoice⟩ := (hs.and (b.choices hs)).exists
  refine ⟨μ,hμ.1,?_⟩
  intro ϑ hϑ
  have hc : 0 < s.L⁻¹ := inv_pos.mpr (zero_lt_one.trans_le (le_max_left ..))
  have hB : 1 ≤ max s.A s.L := s.cap.trans (le_max_left ..)
  have hZ : 0 < b.Z := (Real.exp_pos _).trans_le b.large
  have ha : 0 < μ/4 := div_pos hμ.1 (by norm_num)
  obtain ⟨K,hK,hwide⟩ := (hchoice.and
    (Transfer.eventually_width s.grows hϑ hc hB hZ ha (Real.exp (-s.δ)))).exists
  obtain ⟨z,hz⟩ := hK (2*K+6+1) (Nat.lt_succ_self _)
  refine ⟨K,2*K+6+1,inferInstance,z,hz.chosen,s.d,c.T,s.cuts.pos,c.time,?_⟩
  intro g V S H w
  obtain ⟨u,hu⟩ := hz.allocate_general w hwide
  exact hu.mono fun _ hR => hR.solver hR.correct

end Damping.Clusters.Certified
