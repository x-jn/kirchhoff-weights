module

public import Kirchhoff.Cascade.TrialEdgeCut
public import Kirchhoff.Gevrey.FixedResidual
public import Kirchhoff.Gevrey.FixedResidualAdapter

@[expose] public section

/-!
# Taylor comparisons for the fixed-energy short arcs

The clock used in each variational row is the clock of the same cut as in
the stopping rule. Both half-stays and the chart change are included.

Adapted from Jianuo Xu, `Cascade/CutResidual` and `Cascade/TrialEdgeCut`,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.FixedResidual

open Cascade Cascade.Trial Cascade.EdgeTypes Cascade.Factors Cascade.EdgeSampling Filter
open Cascade.Gluing (Pair)

variable {N : ℕ} {w : ℕ → ℕ}

/-- A single error scale for every actual short arc of every trial. -/
def ArcEstimates (β E a L U D m ε : ℝ) (Ω : Label → ℝ)
    (ω : Mode N → ℝ) (scale : ℕ → ℝ) (data : Data N w Pair) : Prop :=
  ∀ y ∈ data.box, ∀ s, ShortFixed.Estimates β E (Far.activeMax a U) m D (L/2) (ε^2)
    ω scale y s (Far.idealRates Ω a s)

/-- The same actual stop is used by all labels and all estimates on a step. -/
def Flights (β E a L U l u m v r ε : ℝ) (Ω : Label → ℝ)
    (ω : Mode N → ℝ) (scale : ℕ → ℝ) (data : Data N w Pair)
    (nominal actual : Active.Stops N w) : Prop :=
  ∀ y ∈ data.box, ∀ s t, Step s t →
    ShortFixed.Flight β E (Far.activeMax a U) u m (L/2) v r (ε^2) l u
      ω scale y s t (Far.idealRates Ω a s) (nominal y s) (actual y s)

variable {p : ℕ} [NeZero p] {σ : Type*}
  {β E a f g μ D L U m v ρ ε R₀ C : ℝ}
  {b : Values p} {tag : ℕ → σ} {c : Cuts p σ} {x : Points p σ}
  {z z' : Marks p σ} {ν B₀ H₀ : K p σ → ℝ}
  {A : ℕ → PassiveRoute.Piece} {P Q : Active.Periods (S (p := p) (σ := σ))}
  {data : Data N w Pair} {nominal actual : Active.Stops N w}
  {ω : Mode N → ℝ} {scale : ℕ → ℝ}

structure Errors (β E a U D m L v ρ R₀ ε : ℝ) : Prop where
  small : ε ≤ R₀
  velocity : TrialArc.tubeFactor β E (Far.activeMax a U) D m * ε ^ 2 ≤ v / 2
  time : TrialArc.tubeFactor β E (Far.activeMax a U) D m * ε ^ 2 <
    L / 2 * (v / 2) * (ρ / 2)

theorem eventually_errors (β E a U D m : ℝ)
    (hL : 0 < L) (hv : 0 < v) (hρ : 0 < ρ) (hR : 0 < R₀) :
    ∀ᶠ J : ℕ in atTop, Errors β E a U D m L v ρ R₀ (Scale.eps J) := by
  let q := TrialArc.tubeFactor β E (Far.activeMax a U) D m
  have h := (Scale.eps_tendsto.pow 2).const_mul q
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  filter_upwards [Scale.eps_tendsto.eventually_le_const hR, h.eventually_le_const (half_pos hv),
    h.eventually_lt_const (show 0 < L/2 * (v/2) * (ρ/2) by positivity)] with J h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

theorem family_comparisons
    (h : Family β E a f g D m v ρ R₀ μ b tag c x z z' ν B₀ H₀ A P Q)
    (ha : 0 < a) (hv : 0 < v) (hρ : 0 < ρ)
    (hα : 0 ≤ data.α) (hδ : data.δ = fun _ => ε) (hε : 0 ≤ ε)
    (herr : Errors β E a U D m L v ρ R₀ ε)
    (hr : ∀ k, (c k).Regular (base β E a f g b k) (x k) C R₀)
    (href : data.ref = table tag x)
    (ht : ∀ s t, Step s t → ∀ y, nominal y s = trialClock β E a f g b tag c y s)
    (he : ArcEstimates β E a L U D m ε (Ω a f g b) ω scale data)
    (hf : Flights β E a L U (ρ/2) D m v (ρ/2) ε (Ω a f g b) ω scale data nominal actual) :
    ∀ y ∈ data.box, Comparisons I (kind_card p tag) data (maps β E a f g b c)
      β E ω scale actual C (cost β E a U D m L v) y := by
  have hreference (s : Node N w) : Active.reference I (kind_card p tag) data s =
      x (kind p tag s.1) (Wiring.time s).val := by
    unfold Active.reference
    rw [href]
    exact extract_table tag x s
  intro y hy e i j hj
  let s := Wiring.node w e i
  let t := Wiring.node w e j
  have hs : Step s t := Active.step_node hj
  have hq : ‖Active.input I (kind_card p tag) (eraseEnd y) s -
      x (kind p tag s.1) (Wiring.time s).val‖ ≤ R₀ := by
    have hq₀ := input_error I (kind_card p tag) hy hα hδ hε s
    rw [hreference, hδ] at hq₀
    rw [Active.input, eraseEnd_step y hs]
    exact hq₀.trans herr.small
  have hclock : nominal y s = trialClock β E a f g b tag c (eraseEnd y) s := by
    rw [ht s t hs y]
    simp only [trialClock, eraseEnd_step y hs]
  have hf' := eraseEnd_flight hs (hf y hy s t hs)
  rw [hclock] at hf'
  have hstep := cut_step (k₀ := kind p tag e) (a := cutParams β E a f g b (kind p tag e))
    (eraseEnd_mem hy) hs (phase_index p tag e.val) (kind_card p tag e) (kind_card p tag e)
    (profile_rates ha f g b tag s) hv (half_pos hρ).le (half_le_self hρ.le)
    herr.velocity herr.time (eraseEnd_estimates hs (he y hy s))
    (h.frame _) (h.windows _) (hr _) hq hf'
  dsimp only
  rw [hδ, hreference, Wiring.time_node]
  rw [eraseEnd_step y hs, eraseEnd_localArc y hs] at hstep
  simp only [s, Wiring.time_node] at hstep
  exact hstep

#print axioms eventually_errors
#print axioms family_comparisons

end Kirchhoff.Gevrey.FixedResidual
