module

public import Damping.PowersSingleMoment
public import Damping.PowersPrefixBounds

@[expose] public section

/-!
# Exponential norms of the finite initial strings

On the divergent side of the test the exponential moment of the
finite strings must tend to infinity along the full sequence, at every
positive radius. Below one quarter a bound at a single logarithmic
weight and a single radius suffices in the Gevrey reduction.
-/

noncomputable section

open Kirchhoff Set Real Filter MeasureTheory
open scoped Topology

namespace Damping.Terminal.Approximation

open Damping.String

variable {β E δ σ s r ρ p : ℝ} {γ φ : ℝ → ℝ} {P : Approximation β E γ}

/-- On the divergent side a fixed finite projection eventually exceeds
any given bound, uniformly for all sufficiently long truncations. -/
theorem projectedMoment_diverges (P : Approximation β E γ)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hr : 0 < r)
    (hi : Waits.criterion γ φ = ⊤) (C : ℝ) :
    ∃ m : ℕ, ∀ᶠ N in atTop, C < P.projectedMoment (fun x => exp (r * φ x)) N m := by
  by_contra h
  have hb : P.ProjectionBound (fun x => exp (r * φ x)) := by
    refine ⟨C,fun m => ?_⟩
    intro hm
    exact h ⟨m,hm.mono fun _ hN => lt_of_not_ge hN⟩
  obtain ⟨_,_,S,_,_,_,hw⟩ := P.extract_initial_moment (fun _ _ => (exp_pos _).le) hb
  exact (S.solves.finite_of_one_moment S.escape_consequences.2 hγ hφ hr hw).ne hi

/-- The full initial moments of the whole family tend to infinity. -/
theorem initialMoment_tendsto_top (P : Approximation β E γ)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hr : 0 < r)
    (hi : Waits.criterion γ φ = ⊤) :
    Tendsto (P.initialMoment (fun x => exp (r * φ x))) atTop atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  obtain ⟨m,hm⟩ := P.projectedMoment_diverges hγ hφ hr hi C
  exact hm.mono fun N hN => hN.le.trans (P.projectedMoment_le (fun _ _ => (exp_pos _).le) N m)

theorem gevrey_tendsto_top (P : Approximation β E (Powers.power δ σ))
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2)
    (hs : 0 < s) (hsc : s ≤ Powers.critical σ) (hr : 0 < r) :
    Tendsto (P.initialMoment (fun x => exp (2*r*x^(1/s)))) atTop atTop := by
  have hlt := P.strict_power hδ hle
  have hγ := (Powers.regular_iff hδ hσ).mpr (show σ < 1/2 by linarith)
  have hφ : Weight (fun x : ℝ => x^(1/s)) :=
    ⟨fun _ hx _ _ hxy => rpow_le_rpow (zero_le_one.trans hx) hxy (by positivity),
      fun _ hx => rpow_nonneg (zero_le_one.trans hx) _⟩
  exact P.initialMoment_tendsto_top hγ hφ (by positivity : 0 < 2*r)
    ((Powers.integral_gevrey hδ hσ hlt hs).mpr hsc)

theorem log_tendsto_top (P : Approximation β E (Powers.power δ σ))
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) (hp : p ≤ 1) (hr : 0 < r) :
    Tendsto (P.initialMoment
      (fun x => exp (r * LogWeights.criticalWeight σ p (max 4 (2*p)) x))) atTop atTop := by
  have hlt := P.strict_power hδ hle
  have hγ := (Powers.regular_iff hδ hσ).mpr (show σ < 1/2 by linarith)
  exact P.initialMoment_tendsto_top hγ (Powers.shifted_weight hlt.le p) hr
    ((Powers.integral_log_weight hδ hσ hlt p).mpr hp)

theorem Trajectory.initial_coefficients (S : P.Trajectory) (n : ℕ) :
    coeff (S.field 0) n = unweight S.displacement 0 (n+1) ∧
      coeff (velocity S.field 0) n = slots S.speed 0 (n+1) := by
  have ha : RapidOn S.time (positiveModes (unweight S.displacement)) :=
    S.normalized.rapidX.div_freq
  have hb : RapidOn S.time (positiveModes (slots S.speed)) := S.normalized.rapidV
  exact S.solves.coefficients ha hb (left_mem_Ico.mpr S.time_pos) n

/-- The scalar weight, radius and trajectory are all chosen before
the two Gevrey parameters. The inequality is strict at the endpoint. -/
theorem Trajectory.exact_gevrey_of_one_moment
    {Q : Approximation β E (Powers.power δ σ)} (S : Q.Trajectory)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) (hρ : 0 < ρ)
    (hw : Summable (fun n : ℕ => exp (ρ * LogWeights.weight σ n) *
      ((unweight S.displacement 0 n)^2 + (slots S.speed 0 n)^2))) :
    ∀ s r : ℝ, 0 < s → 0 < r →
      (LogWeights.Moment (S.field 0) (velocity S.field 0) s r ↔ Powers.critical σ < s) := by
  have hlt := Q.strict_power hδ hle
  intro s r hs hr
  constructor
  · intro h
    by_contra! hsc
    obtain ⟨ha,hb⟩ := h.gevrey hr S.initial_coefficients
    exact Powers.not_every_gevrey_global (fun n => Powers.power_nonneg hδ.le σ (Nat.cast_nonneg n))
      ha hb S.solves S.escape_consequences.2 (Powers.every_gevrey_global hδ hσ hlt hs hsc)
  · intro hsc
    apply (LogWeights.moment_iff S.initial_coefficients).mpr
    apply hw.of_norm_bounded_eventually_nat
    have h := LogWeights.supercritical_eventually hlt.le hsc (div_pos hr hρ)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
    calc
      _ = ρ * (2 * (r/ρ) * (n : ℝ)^(1/s)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hn hρ.le

/-- A common bound on projections of one initial logarithmic
moment gives the physical singularity with the exact Gevrey threshold.
The prefix assumption is separate from construction of the family. -/
theorem power_of_one_prefix_moment (P : Approximation β E (Powers.power δ σ))
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hle : σ ≤ 1/2) (hρ : 0 < ρ)
    (hb : P.ProjectionBound (fun x => exp (ρ * LogWeights.weight σ x))) :
    ∃ (k : ℕ → ℕ) (Q : Approximation β E (Powers.power δ σ)) (S : Q.Trajectory),
      (∀ N, N ≤ k N) ∧ Q.X = P.X ∘ k ∧ Q.V = P.V ∘ k ∧
      PhysicalSingularity (Powers.power δ σ) (fun _ => 0) S.time ((E/2)/β) S.field ∧
      ∀ s r : ℝ, 0 < s → 0 < r →
        (LogWeights.Moment (S.field 0) (velocity S.field 0) s r ↔ Powers.critical σ < s) := by
  have hγ := (Powers.regular_iff hδ hσ).mpr
    ((P.strict_power hδ hle).trans (by norm_num : (1:ℝ)/4 < 1/2))
  obtain ⟨k,Q,S,hk,hx,hv,hw⟩ := P.extract_initial_moment (fun _ _ => (exp_pos _).le) hb
  exact ⟨k,Q,S,hk,hx,hv,S.smooth_singularity hγ,S.exact_gevrey_of_one_moment hδ hσ hle hρ hw⟩

end Damping.Terminal.Approximation

namespace Damping.Powers

open Damping.Terminal

/-- This Gevrey reduction uses the finite prefixes only on the strict
side. No negative theorem, limiting data or prior solution is an input. -/
theorem gevrey_dirichlet_iff_of_prefixes {δ σ s : ℝ}
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s)
    (hp : critical σ < s → ∃ β E, ∃ P : Approximation β E (power δ σ),
      ∃ ρ > (0 : ℝ), P.ProjectionBound (fun x => exp (ρ * LogWeights.weight σ x))) :
    EveryGevreyDirichlet (power δ σ) s ↔ s ≤ critical σ := by
  have hle : σ ≤ 1/2 := by linarith
  rw [gevrey_dirichlet_iff_wave hs,power_gevrey_wave_iff_global hδ hσ hle hs]
  refine ⟨fun h => ?_,every_gevrey_global hδ hσ hlt hs⟩
  by_contra! hsc
  obtain ⟨β,E,P,ρ,hρ,hb⟩ := hp hsc
  obtain ⟨_,_,S,_,_,_,_,hex⟩ := P.power_of_one_prefix_moment hδ hσ hle hρ hb
  have hw := (hex s 1 hs one_pos).mpr hsc
  obtain ⟨ha,hb'⟩ := hw.gevrey one_pos S.initial_coefficients
  exact not_every_gevrey_global (fun n => power_nonneg hδ.le σ (Nat.cast_nonneg n))
    ha hb' S.solves S.escape_consequences.2 h

end Damping.Powers
