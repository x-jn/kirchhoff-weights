module

public import Kirchhoff.Cascade.Residual
public import Kirchhoff.Cascade.FarParameters

@[expose] public section

set_option linter.concreteInstances false

/-!
# Seed and arc estimates from the same calibration

A sufficiently large initial index makes the joined seed admissible and
gives the bounds on all independently started trial arcs. The index is
uniform over the normalized frequencies in the fixed box and independent
of the length of the finite itinerary.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Active

open Filter
open Gluing (Pair)

variable {β E a α κ μ B L U u m : ℝ}

/-- The trial box is nonempty before any equation has been matched. Its
seed uses the marked pairs, while its reference can have two distinct
copies of a join. The required estimates concern every input of this box. -/
theorem eventually_calibrated [Kirchhoff.Cascade.Growth] [Kirchhoff.Cascade.Speed a] (hβ : 0 < β) (hE : 0 ≤ E) (ha : 1 < a)
    (hα : 0 < α) (hκ : 0 < κ) (hk : κ = Real.log a / 3)
    (hμ : α < μ) (hB : 0 ≤ B) (hL : 0 < L) (hU : 0 < U)
    (hu : 0 < u) (hm : 0 < m) :
    ∀ᶠ J : ℕ in atTop, ∀ {N S K : ℕ} {w : ℕ → ℕ} {Ω : Label → ℝ} {D : Data N w Pair},
      Real.exp (4 * κ * J) ≤ S → ∀ h : Frequencies.Admissible S Ω,
      (∀ i, L * a ^ i.1 ≤ Ω i ∧ Ω i ≤ U * a ^ i.1) → Parameters.Waits K J w →
      D.δ = δ κ J → D.α = α → D.R = R α J → D.ρ = Frequencies.ρ S Ω a →
      D.C = Far.slowBound β E a U u → Residual.ReferenceDecay D μ B →
      D.box.Nonempty ∧ ((∀ s, 2*m^2 ≤ Modal.Mark.margin β E 0 0 (activeMark s)
        (fun i => D.ref s i.val)) → Far.ArcEstimates β E a κ L U u m J Ω
          (fun i => freq (h.embedding i.val)) (fun j => S * a^j) D) := by
  filter_upwards [Residual.eventual_seed (E := Pair) hκ hB hα.le hμ,
    TrialArc.eventually_bounds ha hα hκ hk hβ hE hm hL hU u (Far.slowBound β E a U u)]
    with J hseed harc N S K w Ω D hS h hΩ hw hδ hαD hR hρ hC href
  have hc : 0 ≤ D.C := (Far.slowBound_pos β E a U hu).le.trans hC.ge
  have hp : ∀ j i, 0 ≤ D.ρ j i := by
    rw [hρ]
    exact fun j i => (h.rho_pos (zero_lt_one.trans ha) j i).le
  refine ⟨⟨D.seed, hseed N w D hαD hδ hR hc hp hw.lower href⟩, ?_⟩
  intro hmarg x hx s
  exact harc hS h (fun i => (hΩ i).1) (fun i => (hΩ i).2) hw.steps hρ hR hδ
    (hα.le.trans hαD.ge) hc hC.le hx s (hmarg s)

end Kirchhoff.Cascade.Trial.Active
