module

public import Kirchhoff.Gevrey.ArcStabilityFlow
public import Kirchhoff.Gevrey.ShortFixed

@[expose] public section

/-!
# Uniform comparison on the autonomous trial tables

Packaging the two ordered trajectories at each node permits a comparison
between trial tables of different truncations. The same estimates feed the
fixed-time and the crossing-time comparisons.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ArcStability

open Set Modal Cascade Cascade.ShortArcs Cascade.ReturnResidual
open Cascade.Trial

variable {ι : Type*} [Fintype ι] {β E H T t ε D : ℝ} {ρ η : ι → ℝ}
  {f g : ℝ → State ι} {c d X : ℝ → ℝ}

/-- A single ordered trial trajectory compared with its ideal active arc. -/
structure Single (β H T ε : ℝ) (ρ η : ι → ℝ) (f g : ℝ → State ι)
    (c d X : ℝ → ℝ) : Prop where
  actual : Arc β H T ρ f c X
  ideal : Arc β H T η g d 0
  rates : ∀ i, |ρ i - η i| ≤ ε
  state : ∀ t ∈ Icc 0 T, ‖f t - g t‖ ≤ ε
  passive : ∀ t ∈ Icc 0 T, |X t| ≤ ε

def tangentFactor (H : ℝ) : ℝ := slope H + (1 + H + H) * H

theorem tangentFactor_nonneg (hH : 0 ≤ H) : 0 ≤ tangentFactor H :=
  add_nonneg (slope_nonneg hH) (by positivity)

theorem Single.tangent (h : Single β H T ε ρ η f g c d X)
    (hn : Fintype.card ι ≤ 3) (hH : 0 ≤ H) (ht : t ∈ Icc 0 T) :
    ‖drift ρ (c t) (f t) - drift η (d t) (g t)‖ ≤ tangentFactor H * ε := by
  have hε := (abs_nonneg _).trans (h.passive t ht)
  have hcd := h.actual.diff h.ideal hn ht
  simp only [Pi.zero_apply, sub_zero] at hcd
  have he := drift_bound hH (show 0 ≤ 6 * H by positivity) hε h.actual.rates h.rates
    (h.actual.coeff_le t ht) (h.ideal.coeff_le t ht)
    (hcd.trans (add_le_add le_rfl (h.passive t ht))) (h.ideal.state_le t ht)
  refine he.trans ?_
  have hs := mul_le_mul_of_nonneg_left (h.state t ht) (slope_nonneg hH)
  unfold tangentFactor
  unfold slope at hs ⊢
  linarith only [hs]

theorem Single.comparison {f₁ f₂ g₁ g₂ : ℝ → State ι} {c₁ c₂ d₁ d₂ X₁ X₂ : ℝ → ℝ}
    (h₁ : Single β H T ε ρ η f₁ g₁ c₁ d₁ X₁)
    (h₂ : Single β H T ε ρ η f₂ g₂ c₂ d₂ X₂)
    (hn : Fintype.card ι ≤ 3) (hH : 1 ≤ H) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hsmall : 2 * gain H T * ε ≤ 1)
    (hi : ‖f₁ 0 - f₂ 0‖ ≤ H * D)
    (hi' : ‖f₁ 0 - f₂ 0 - (g₁ 0 - g₂ 0)‖ ≤ ε * D)
    (hfb : Feedback T ε D c₁ c₂ X₁ X₂) (ht : t ∈ Icc 0 T) :
    Comparison (cost H T) ε D ρ η (f₁ t) (f₂ t) (g₁ t) (g₂ t)
      (c₁ t) (c₂ t) (d₁ t) (d₂ t) (X₁ t) (X₂ t) :=
  pair_stability h₁.actual h₂.actual h₁.ideal h₂.ideal hn hH hT hD hε hε₁ hsmall
    h₁.rates hi hi' h₁.state h₂.state h₁.passive hfb ht


open Cascade.Trial.ArcTable (fixedInput fixedArc)

variable {N : ℕ} {w : ℕ → ℕ} {s : Node N w}
  {x : Table N w Gluing.Pair} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
  {H₀ m ν δ : ℝ} {e : ι ≃ ↥(activeModes s)}

/-- The tolerance ε includes the fixed-time comparison factor of a single
arc. The enlarged H bounds rates, states, and coefficients. -/
theorem Single.of_trial
    (h : ShortFixed.Estimates β E H₀ m T ν δ ω σ x s (η ∘ e.symm))
    (he : ∀ i, Trial.rates ω σ s (e i).val = ρ i)
    (hρ : H₀ + 1 ≤ H) (hv : E + 2 ≤ H) (hc : β + E + 1 ≤ H)
    (hδ : δ ≤ ε) (hsmall : activeCost β E H₀ T m * δ ≤ ε) :
    Single β H T ε ρ η
      (fun t => reorder e (restrict (activeModes s) (fixedArc β E ω σ x s t)))
      (fun t => reorder e (TrialArc.ideal β E x s (η ∘ e.symm) t))
      (fun t => Modal.coeff β (fixedArc β E ω σ x s t))
      (fun t => Modal.coeff β (TrialArc.ideal β E x s (η ∘ e.symm) t))
      (fun t => ∑ i ∈ (activeModes s)ᶜ, (fixedArc β E ω σ x s t).1 i ^ 2) := by
  have hb : 0 ≤ β := h.hB.trans h.hb
  have hrate (i) (hi : i ∈ activeModes s) : |Trial.rates ω σ s i| ≤ H :=
    (h.hρ i hi).trans (by linarith only [hρ])
  have hη (i : ↥(activeModes s)) : |(η ∘ e.symm) i| ≤ H := by
    have hu := h.hρη i
    rw [abs_sub_comm] at hu
    have hu₁ : |(η ∘ e.symm) i| ≤ |(η ∘ e.symm) i - Trial.rates ω σ s i.val| +
        |Trial.rates ω σ s i.val| := by
      simpa only [sub_add_cancel] using abs_add_le ((η ∘ e.symm) i - Trial.rates ω σ s i.val)
        (Trial.rates ω σ s i.val)
    exact hu₁.trans
      ((add_le_add (hu.trans h.hε) (h.hρ i.val i.property)).trans
        (by linarith only [hρ]))
  have he₀ := (ideal_energy ((sq_nonneg m).trans h.hmargin)).le
  have hA := Arc.of_restrict (activeModes s) hb h.energy_eq.le hrate hv hc T
  have hB := Arc.of_ideal hb he₀ hη hv hc T
  refine ⟨hA.reindex e he, hB.reindex e (by simp), ?_, ?_, ?_⟩
  · intro i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, he i]
      using (h.hρη (e i)).trans hδ
  · intro t ht
    exact (norm_reorder_sub_le e ..).trans ((h.active ht).1.trans hsmall)
  · intro t ht
    simpa only [ShortFixed.B, sub_zero] using (h.hfreeze t ht).trans hδ

/-- In an ideal branch chart the nominal trajectory is literally the
section trajectory in the fixed space. -/
theorem Single.of_realizes [DecidableEq ι] {o : ι} {q : Mark.Coords o}
    {a : Parameters ι}
    (hx : Realizes e x q)
    (h : ShortFixed.Estimates a.1.1 a.1.2 H₀ m T ν δ ω σ x s (a.2 ∘ e.symm))
    (he : ∀ i, Trial.rates ω σ s (e i).val = ρ i)
    (hρ : H₀ + 1 ≤ H) (hv : a.1.2 + 2 ≤ H) (hc : a.1.1 + a.1.2 + 1 ≤ H)
    (hδ : δ ≤ ε) (hsmall : activeCost a.1.1 a.1.2 H₀ T m * δ ≤ ε) :
    Single a.1.1 H T ε ρ a.2
      (fun t => reorder e (restrict (activeModes s) (fixedArc a.1.1 a.1.2 ω σ x s t)))
      (Mark.arc (a, q))
      (fun t => Modal.coeff a.1.1 (fixedArc a.1.1 a.1.2 ω σ x s t))
      (fun t => Modal.coeff a.1.1 (Mark.arc (a, q) t))
      (fun t => ∑ i ∈ (activeModes s)ᶜ, (fixedArc a.1.1 a.1.2 ω σ x s t).1 i ^ 2) := by
  simpa only [hx.ideal_eq a, hx.coeff_eq a] using
    Single.of_trial h he hρ hv hc hδ hsmall

end Kirchhoff.Gevrey.ArcStability
