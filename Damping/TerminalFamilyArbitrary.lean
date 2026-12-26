module

public import Damping.TerminalFamily
public import Weights.PhaseArbitraryLower

@[expose] public section

/-!
# The rounded construction for arbitrary admissible arrays

The hypotheses concern finite corrections at real scales. All bounds are
for one set of rounded frequencies and one trajectory at each scale.
In particular no condition on the damping at adjacent frequencies occurs.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Unified.Stage Damping.String Set MeasureTheory

local notation "β₀" => (1/2000 : ℝ)
local notation "E₀" => (1001/2000 : ℝ)

/-- Here `b` and `δ` bound the finite time and energy drop before
normalizing the coefficient to `1 + s`. -/
def QuantitativeSolution (ω : Label → ℕ) (R a L A μ : ℝ) (H : ℕ → ℝ)
    (g : ℝ → ℝ) (b δ T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  FamilySolution ω R a L A μ 16000 H g T ((E₀/2)/β₀) u ∧
  T ≤ √β₀ * b ∧ doubledEnergy u 0 = E₀ / β₀^2 ∧
  (∀ t ∈ Ico 0 T, E₀ / β₀^2 - δ / β₀^2 ≤ doubledEnergy u t) ∧
  4 * (∫ t in Ico 0 T, spatialPower g u t) ≤ δ / β₀^2

theorem at_scale {R a L A θ μ b δ : ℝ} {g : ℝ → ℝ} {V S H : ℝ → ℕ → ℝ}
    {Q : Approximation β₀ E₀ g} {e : Label → ℕ}
    (w : WaitFamily a A θ g V S H) (hs : Schedule a R (V R) (S R) (H R)) (hμ : 0 < μ)
    (h : Q.LabelBound e R a L A μ 4 (H R))
    (hfinish : ∀ N, Q.finish N ≤ b)
    (hcost : ∀ N : ℕ, 0 < N → ∀ t ∈ Icc 0 (Q.finish N),
      E₀ - δ ≤ modalEnergy β₀ (Q.X N) (Q.V N) t) :
    ∃ (T : ℝ) (u : ℝ → ℝ → ℝ),
      QuantitativeSolution (fun i => e i + 1) R a L A μ (H R) g b δ T u := by
  obtain ⟨Z⟩ := Q.extract
  have hu := Z.family_solution w hs hμ (by norm_num : (0:ℝ) ≤ 4) h
  rw [show (2/β₀)*4 = 16000 by norm_num] at hu
  exact ⟨Z.time,Z.field,hu,Z.family_cost hu hfinish hcost⟩

end Damping.Terminal

namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Damping.Clusters Damping.Terminal Filter
open Stage.Restore (profileConstant)

variable {γ φ g : ℝ → ℝ} {s : Certified γ φ} {p K : ℕ} [NeZero p] {z : Param p}
    {μ d T ϑ : ℝ} {V S H : ℝ → ℕ → ℝ}

local notation "Ω₀" => Ω s.a 1 (18/5) (factors z)
local notation "B₀" => profileConstant s.a s.A (1/2000) (1001/2000)
local notation "rate₀" R => Stage.count (width K) * Stage.total s.a R (V R) (H R)
local notation "loss₀" R => 4 * Damping.Arcs.ceiling B₀ * T * (rate₀ R)

/-- Quantitative version with the cap of the geometric certificate. -/
theorem arbitrary_blowup (w : Stage.WaitFamily s.a s.A ϑ g V S H)
    (hμ : 0 < μ) (hz : s.Selected μ K z) (hd : 0 < d) (hT : 0 < T)
    (hs : ∀ᶠ R : ℝ in atTop, ArbitrarySolverAt s μ K z d T R g (V R) (S R) (H R)) :
    ∀ᶠ R : ℝ in atTop, ∃ (ω : Label → ℕ) (τ : ℝ) (u : ℝ → ℝ → ℝ),
      (∀ i, |(ω i : ℝ) - R * Ω₀ i| ≤ 1/2) ∧
      QuantitativeSolution ω R s.a s.lo s.A μ (H R) g (T * (rate₀ R)) (loss₀ R) τ u := by
  filter_upwards [fixed_envelope w hμ hz hd hT hs,w.schedules] with R hR hw
  obtain ⟨Q,e,hr,he,ht,hcost⟩ := hR
  obtain ⟨τ,u,hu⟩ := at_scale w hw hμ he ht hcost
  refine ⟨fun i => e i + 1,τ,u,?_,hu⟩
  intro i
  rw [Damping.String.freq_cast]
  exact hr i

end Kirchhoff.Weights.Phase.Atomic
