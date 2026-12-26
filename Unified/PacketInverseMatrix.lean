module

public import Unified.PacketInverseStep
public import Unified.StagePhysicalError
public import Unified.PacketForecastFrame

@[expose] public section

/-!
# Restoring the actual damped matrix on an appended edge

The transfer is evaluated on the complete packet stiffness. The
comparison only uses values up to the shorter of the two stops.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Cascade Cascade.Directions Damping.Arcs Set Real MeasureTheory
open Damping.Waits (nodeGen_of_edge err freq_pos)
open Weights.Cluster (Band Param Packets)

variable {σ : Type} {p M j : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {D : support (M+1) → Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {H B C : ℝ} {L : ℕ → support (M+1) → ℝ}
    {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {stop : X → ℕ → Packets D r → ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {a R β J N U T Z δ : ℝ} {V : ℕ → ℝ}
    {z : c.Path} {κ : ℕ → Packets D r → ℝ}

local notation "λ₀" => Damping.Waits.freq

def observed (a R β : ℝ) (ω : Label → ℝ) (γ : ℝ → ℝ)
    (M : ℕ) (i : Label) (coeff : ℝ → ℝ) (t : ℝ) : Op :=
  ofPairOp (Oop (√β * γ (ω i) / ω i) coeff (ω i / λ₀ R a (M/4)) t)

theorem Centre.physical (h : g.Centre β γ ω z κ a R)
    (i : c.Slot) (hω : 0 < ω (c.slotLabel i)) (hj : c.center M ≤ j) (hj' : j < c.N) :
    Passive.physical (g.external a R β γ ω z κ (c.slotLabel i)) (g.exponent z κ i) j =
      observed a R β ω γ M (c.slotLabel i) (g.phaseField z κ j) (g.phaseTime z κ j) := by
  have he := nodeGen_of_edge c.short c.long c.out (m := M) hj hj'
  have hd : √β * γ (ω (c.slotLabel i)) / λ₀ R a (M/4) =
      ω (c.slotLabel i) / λ₀ R a (M/4) * (√β * γ (ω (c.slotLabel i)) / ω (c.slotLabel i)) := by
    rw [div_eq_mul_inv (_ * _) (λ₀ R a (M/4)),div_eq_mul_inv _ (λ₀ R a (M/4))]
    field_simp [hω.ne']
  rw [Passive.physical,h.loss]
  dsimp only
  rw [Stage.exponent,Stage.damping,
    g.external_apply a R β γ ω z κ _ hj',he,hd,observed,Oop,map_smul,neg_mul]
  rfl

theorem Trials.discrepancy (h : g.Trials f stop L H B C) (x : X)
    (hcentre : g.Centre β γ ω (f x) (stop x) a R)
    (hw : Schedule a R V c.short c.long)
    (hh : Damping.Arcs.ceiling H ≤ N) (ht : g.T ≤ N)
    (hT : N ≤ T) (hU : factor N N ≤ U) (hZ : 2 * Passive.price U T * J ≤ Z)
    (i : c.Slot) (hfreq : Passive.Test a R β (γ (ω (c.slotLabel i))) (ω (c.slotLabel i)) J
      (c.slotLabel i).1) (hd : 0 ≤ γ (ω (c.slotLabel i)))
    (hj : c.center M ≤ j) (hj' : j < c.N)
    {w : Forecast.Orbit Label} (hp : w.Regular N)
    (hstop : |g.phaseTime (f x) (stop x) j - w.duration| ≤ δ)
    (hfield : ∀ u, u ∈ Icc 0 (g.phaseTime (f x) (stop x) j) → u ∈ Icc 0 w.duration →
      |g.phaseField (f x) (stop x) j u - w.coeff u| ≤ δ) :
    ‖Passive.physical (g.external a R β γ ω (f x) (stop x) (c.slotLabel i))
        (g.exponent (f x) (stop x) i) j -
      observed a R β ω γ M (c.slotLabel i) w.coeff w.duration‖ ≤
        Z * λ₀ R a (c.slotLabel i).1 * err V R a (M/4) * δ := by
  have ho := hfreq.positive
  rw [hcentre.physical i ho hj hj']
  have hf := Damping.Waits.freq_pos hw.rpos hw.apos (M/4)
  have hρ : 0 ≤ ω (c.slotLabel i) / λ₀ R a (M/4) := (div_pos ho hf).le
  have hshear := div_nonneg (mul_nonneg (sqrt_nonneg β) hd) ho.le
  have htime := g.phaseTime_mem (f x) (stop x) j
  have hctl := Loss.shorten ((h.phaseControl x hj').enlarge hh) htime
  have h₁ := Passive.original_stops hctl hp.control (g.phaseField_continuous _ _ j)
    hp.cont (mul_nonneg hρ hshear) hfreq.shear (htime.2.trans ht) hp.time.2 hT hU hstop hfield
  have hT₀ := hp.control.pos.le.trans hT
  have hU₀ := (factor_nonneg hp.control.pos.le _).trans hU
  have hprice : 0 ≤ 2 * Passive.price U T := by unfold Passive.price; positivity
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans hstop))
  refine (mul_le_mul_of_nonneg_left (hfreq.slow hw (M/4)) hprice).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ (Damping.Waits.freq_pos hw.rpos hw.apos _).le)
    (hw.errpos _).le

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
