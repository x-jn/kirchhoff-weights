module

public import Damping.TerminalFamilyCap
public import Weights.PhaseArbitraryZero

@[expose] public section

/-!
# What a fixed waiting family yields on the real string

The nominal frequencies do not depend on the actual waiting arrays.
All later inequalities concern one field on its full interval of existence.
-/

noncomputable section
namespace Kirchhoff.Threshold

open Cascade Cascade.Factors Weights Weights.Coupled Weights.Phase Unified
open Damping.Clusters Damping.Terminal Set MeasureTheory Filter
open Stage.Restore (profileConstant)
open scoped Topology

/-- One starting scale for the prescribed family and prescribed accuracy.
The frequency data include the coefficient exception at the first F label. -/
def WaitingConclusion (a L A μ : ℝ) (Ω₀ : Label → ℝ)
    (g : ℝ → ℝ) (H : ℝ → ℕ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ R₀ ≥ (1 : ℝ), ∀ R ≥ R₀,
    ∃ (ω : Label → ℕ) (τ : ℝ) (u : ℝ → ℝ → ℝ),
      (∀ i, |(ω i : ℝ) - R * Ω₀ i| ≤ 1/2) ∧
      (∀ m i, i ∈ activeAt m → (ω i : ℝ) ≤ A * Damping.Waits.freq R a (m/4)) ∧
      FamilySolution ω R a L A μ 16000 (H R) g τ (1001/2) u ∧
      τ < ε ∧ doubledEnergy u 0 = 2002000 ∧
      (∀ t ∈ Ico 0 τ, 2002000 - ε ≤ doubledEnergy u t) ∧
      4 * (∫ t in Ico 0 τ, Damping.String.spatialPower g u t) < ε

variable {γ φ g : ℝ → ℝ} {s : Certified γ φ} {p K : ℕ} [NeZero p] {z : Param p}
    {μ d T ϑ : ℝ} {V S H : ℝ → ℕ → ℝ}

local notation "β₀" => (1/2000 : ℝ)
local notation "E₀" => (1001/2000 : ℝ)
local notation "B₀" => profileConstant s.a s.A β₀ E₀

theorem waiting_of_solver (w : Stage.WaitFamily s.a s.paperCap ϑ g V S H)
    (hμ : 0 < μ) (hz : s.Selected μ K z) (hd : 0 < d) (hT : 0 < T)
    (hs : ∀ᶠ R : ℝ in atTop, Atomic.ArbitrarySolverAt s μ K z d T R g (V R) (S R) (H R)) :
    WaitingConclusion s.a s.lo s.paperCap μ (Ω s.a 1 (18/5) (factors z)) g H := by
  intro ε hε
  have hrate := w.toFamily.total_tendsto.const_mul (Stage.count (width K) : ℝ)
  have ht := (hrate.const_mul T).const_mul (Real.sqrt β₀)
  have he := (hrate.const_mul (4 * Damping.Arcs.ceiling B₀ * T)).div_const (β₀^2)
  simp only [mul_zero,zero_div] at ht he
  obtain ⟨R₀,hR⟩ := eventually_atTop.1
    ((Atomic.paper_blowup w hμ hz hd hT hs).and
      ((ht.eventually_lt_const hε).and (he.eventually_lt_const hε)))
  refine ⟨max 1 R₀,le_max_left ..,?_⟩
  intro R hR₀
  obtain ⟨⟨ω,τ,u,hω,ha,hu,hτ,hi,hr,hl⟩,ht₀,he₀⟩ := hR R ((le_max_right ..).trans hR₀)
  rw [show (E₀/2)/β₀ = 1001/2 by norm_num] at hu
  rw [show E₀/β₀^2 = 2002000 by norm_num] at hi hr
  exact ⟨ω,τ,u,hω,ha,hu,hτ.trans_lt ht₀,hi,
    fun t h => (sub_le_sub_left he₀.le _).trans (hr t h),hl.trans_lt he₀⟩

end Kirchhoff.Threshold
