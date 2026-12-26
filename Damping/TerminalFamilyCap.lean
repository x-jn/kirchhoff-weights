module

public import Damping.TerminalFamilyArbitrary
public import Weights.PhaseArbitraryCap

@[expose] public section

/-!
# One cap for the admissibility hypothesis and all active frequencies

The geometric and dynamical inputs are separated. The admissible family
is fixed before taking the large-scale limit. The finite solver is the
only dynamical input.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Damping.Clusters Damping.Terminal Filter
open Stage.Restore (profileConstant)

variable {γ φ g : ℝ → ℝ} {s : Certified γ φ} {p K : ℕ} [NeZero p] {z : Param p}
    {μ d T ϑ : ℝ} {V S H : ℝ → ℕ → ℝ}

local notation "Ω₀" => Ω s.a 1 (18/5) (factors z)
local notation "B₀" => profileConstant s.a s.A (1/2000) (1001/2000)
local notation "rate₀" R => Stage.count (width K) * Stage.total s.a R (V R) (H R)
local notation "loss₀" R => 4 * Damping.Arcs.ceiling B₀ * T * (rate₀ R)

theorem paper_blowup (w : Stage.WaitFamily s.a s.paperCap ϑ g V S H)
    (hμ : 0 < μ) (hz : s.Selected μ K z) (hd : 0 < d) (hT : 0 < T)
    (hs : ∀ᶠ R : ℝ in atTop, ArbitrarySolverAt s μ K z d T R g (V R) (S R) (H R)) :
    ∀ᶠ R : ℝ in atTop, ∃ (ω : Label → ℕ) (τ : ℝ) (u : ℝ → ℝ → ℝ),
      (∀ i, |(ω i : ℝ) - R * Ω₀ i| ≤ 1/2) ∧
      (∀ m i, i ∈ activeAt m → (ω i : ℝ) ≤ s.paperCap * Damping.Waits.freq R s.a (m/4)) ∧
      QuantitativeSolution ω R s.a s.lo s.paperCap μ (H R) g (T * (rate₀ R)) (loss₀ R) τ u := by
  filter_upwards [fixed_cap w hμ hz hd hT hs,w.schedules] with R hR hw
  obtain ⟨Q,e,hr,he,hact,ht,hcost⟩ := hR
  obtain ⟨τ,u,hu⟩ := at_scale w hw hμ he ht hcost
  refine ⟨fun i => e i + 1,τ,u,?_,?_,hu⟩
  · intro i
    rw [Damping.String.freq_cast]
    exact hr i
  intro m i hi
  rw [Damping.String.freq_cast]
  exact hact m i hi

end Kirchhoff.Weights.Phase.Atomic
