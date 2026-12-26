module

public import Kirchhoff.Gevrey.ArcStabilityData
public import Kirchhoff.Gevrey.EventDiffArc
public import Kirchhoff.Gevrey.EventDiffLift
public import Kirchhoff.Gevrey.ShortFixedPattern

@[expose] public section

/-!
# Choice of constants for the two-table estimate

The coefficient and time bound depends on the fixed box and the nominal
time Lipschitz bound. An arbitrary accuracy is then achieved by choosing
a small tolerance for a single-arc comparison, a smaller tolerance for
passive feedback, and finally a sufficiently large starting generation.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ArcStability

open Filter Cascade
open scoped Topology

variable {B : Box} {L δ ε ζ : ℝ} {J : ℕ}

/-- A common bound for the short arcs, including restoration at time zero. -/
def size (B : Box) : ℝ :=
  max 1 (max (Far.activeMax B.a B.U + 1)
    (max (B.E + 2) (max (B.β + B.E + 1) (EventDiff.liftFactor B.β B.E B.d))))

theorem size_one (B : Box) : 1 ≤ size B := le_max_left _ _

theorem size_rate (B : Box) : Far.activeMax B.a B.U + 1 ≤ size B :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem size_state (B : Box) : B.E + 2 ≤ size B :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem size_coeff (B : Box) : B.β + B.E + 1 ≤ size B :=
  (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

theorem size_lift (B : Box) : EventDiff.liftFactor B.β B.E B.d ≤ size B :=
  (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

/-- Lower bound on normal speed in the ideal system. -/
def normal (B : Box) := (B.L / 4) * B.d

theorem normal_pos (B : Box) : 0 < normal B := mul_pos (by linarith [B.hL]) B.hd

/-- Common Lipschitz constant, independent of accuracy, waits and cutoffs. -/
def factor (B : Box) (L : ℝ) := max (cost (size B) B.D) (1 + |L|)

theorem factor_pos (B : Box) (L : ℝ) : 0 < factor B L :=
  lt_of_lt_of_le (by positivity) (le_max_right _ _ : 1 + |L| ≤ factor B L)

abbrev tube (B : Box) := TrialArc.tubeFactor B.β B.E (Far.activeMax B.a B.U) B.D B.d


/-- Tolerances independent of the starting generation. -/
structure Accuracy (B : Box) (L δ ε ζ : ℝ) : Prop where
  positive : 0 < ε
  unit : ε ≤ 1
  close : 2 * gain (size B) B.D * ε ≤ 1
  tangent : EventDiff.arcError (size B) B.D * ε ≤ normal B / 2 / 2
  hit : EventDiff.eventError (size B) B.D L (normal B) * ε ≤ min δ 1
  passive_pos : 0 < ζ
  passive : ζ ≤ ε
  margin : (B.β + B.E + 3) * ζ ≤ B.d ^ 2 / 2
  lift : EventDiff.liftError B.β B.E B.d * ζ ≤ ε

structure ScaleBounds (B : Box) (ε ζ : ℝ) (J : ℕ) : Prop where
  reference : Scale.eps J ≤ B.d
  rounding : Scale.eps J ^ 2 ≤ B.L / 4
  start : Scale.eps J ^ 2 ≤ ζ
  state : tube B * Scale.eps J ^ 2 ≤ ε
  time : tube B * Scale.eps J ^ 2 / (B.L / 2 * (B.d / 2)) ≤ ε

private theorem eventually_small {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (C : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, C * f n ≤ δ := by
  have h := hf.const_mul C
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hδ)

theorem accuracy_exists (B : Box) (L : ℝ) (hδ : 0 < δ) :
    ∃ ε ζ, Accuracy B L δ ε ζ := by
  have h₁ := eventually_small Scale.eps_tendsto (2 * gain (size B) B.D) zero_lt_one
  have h₂ := eventually_small Scale.eps_tendsto (EventDiff.arcError (size B) B.D)
    (half_pos (half_pos (normal_pos B)))
  have h₃ := eventually_small Scale.eps_tendsto
    (EventDiff.eventError (size B) B.D L (normal B)) (lt_min hδ zero_lt_one)
  obtain ⟨n, hg, ha, he⟩ := (h₁.and (h₂.and h₃)).exists
  have hn := Scale.eps_pos n
  have h₄ := Scale.eps_tendsto.eventually (ge_mem_nhds hn)
  have h₅ := eventually_small Scale.eps_tendsto (B.β+B.E+3)
    (half_pos (pow_pos B.hd 2))
  have h₆ := eventually_small Scale.eps_tendsto (EventDiff.liftError B.β B.E B.d) hn
  obtain ⟨j, hj, hm, hl⟩ := (h₄.and (h₅.and h₆)).exists
  exact ⟨Scale.eps n, Scale.eps j, hn, Scale.eps_le_one n, hg, ha, he,
    Scale.eps_pos j, hj, hm, hl⟩


theorem Accuracy.scales (a : Accuracy B L δ ε ζ) :
    ∀ᶠ J : ℕ in atTop, ScaleBounds B ε ζ J := by
  have h₂ : Tendsto (fun J => Scale.eps J ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using Scale.eps_tendsto.pow 2
  have hL : 0 < B.L / 4 := by linarith [B.hL]
  filter_upwards [Scale.eps_tendsto.eventually (ge_mem_nhds B.hd),
    h₂.eventually (ge_mem_nhds hL), h₂.eventually (ge_mem_nhds a.passive_pos),
    eventually_small h₂ (tube B) a.positive,
    eventually_small h₂ (tube B / (B.L/2 * (B.d/2))) a.positive] with J hj hr hs hu ht
  rw [div_mul_eq_mul_div] at ht
  exact ⟨hj,hr,hs,hu,ht⟩

#print axioms accuracy_exists
#print axioms Accuracy.scales

end Kirchhoff.Gevrey.ArcStability
