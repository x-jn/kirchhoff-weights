module

public import Weights.PhaseArbitraryBounds

@[expose] public section

/-!
# The nominal lower frequency in the rounded estimate

The reciprocal frequency bound used by the transfer estimates
equals half the lower endpoint in the geometric certificate.
The initial envelope thus uses the same lower constant as the
nominal label family.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Damping.Clusters Filter Set
open Stage.Restore (profileConstant profileConstant_pos)

variable {γ φ g : ℝ → ℝ} {s : Certified γ φ} {p K : ℕ} [NeZero p] {z : Param p}
    {μ d T ϑ : ℝ} {V S H : ℝ → ℕ → ℝ}

local notation "β₀" => (1/2000 : ℝ)
local notation "E₀" => (1001/2000 : ℝ)
local notation "B₀" => profileConstant s.a s.A β₀ E₀
local notation "Ω₀" => Ω s.a 1 (18/5) (factors z)
local notation "rate₀" R => Stage.count (width K) * Stage.total s.a R (V R) (H R)

theorem scale_lower (s : Certified γ φ) : s.L⁻¹ = s.lo/2 := by
  have hl := half_pos s.box.pos
  have hu : s.lo/2 ≤ 1 := (half_le_self s.box.pos.le).trans s.box.lower.le
  rw [Certified.L,one_mul,max_eq_right ((one_le_inv₀ hl).mpr hu),inv_inv]

theorem nominal_bounds (hz : s.Selected μ K z) (i : Label) :
    s.lo * s.a ^ i.1 ≤ Ω₀ i ∧ Ω₀ i ≤ 18/5 * s.hi * s.a ^ i.1 := by
  simpa only [one_mul] using hz.chosen.bounds i

theorem fixed_envelope (w : Stage.WaitFamily s.a s.A ϑ g V S H)
    (hμ : 0 < μ) (hz : s.Selected μ K z) (hd : 0 < d) (hT : 0 < T)
    (hs : ∀ᶠ R : ℝ in atTop, ArbitrarySolverAt s μ K z d T R g (V R) (S R) (H R)) :
    ∀ᶠ R : ℝ in atTop, ∃ (Q : Damping.Terminal.Approximation β₀ E₀ g) (e : Label ↪ ℕ),
      (∀ i, |freq (e i) - R * Ω₀ i| ≤ 1/2) ∧
      Q.LabelBound e R s.a s.lo s.A μ 4 (H R) ∧
      (∀ N, Q.finish N ≤ T * (rate₀ R)) ∧
      ∀ N : ℕ, 0 < N → ∀ t ∈ Icc 0 (Q.finish N),
        E₀ - 4 * Damping.Arcs.ceiling B₀ * T * (rate₀ R) ≤
          Kirchhoff.modalEnergy β₀ (Q.X N) (Q.V N) t := by
  filter_upwards [arbitrary_exact w hμ hz hd hT hs] with R hR
  obtain ⟨Q,e,he,hcap,hfill,ht,hcost⟩ := hR
  rw [scale_lower s] at hcap
  refine ⟨Q,e,he,⟨e.injective,hcap,?_,?_⟩,ht,hcost⟩
  · intro n hn
    rw [hfill,Frequencies.fill_off e _ hn]
  intro i hi hne
  rw [hfill,Frequencies.fill_apply,Join.dataBound,
    ite_eq_left (show 1 ≤ i.1 ∧ i ≠ (1,.F) from ⟨hi,hne⟩)]

end Kirchhoff.Weights.Phase.Atomic
