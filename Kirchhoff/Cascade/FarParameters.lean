module

public import Kirchhoff.Cascade.FarMatching
public import Kirchhoff.Cascade.TrialArcBounds
public import Kirchhoff.Cascade.TrialFlight
public import Kirchhoff.Cascade.MarkedSelection

@[expose] public section

/-!
# Simultaneous parameters for the actual trial problem

The upper bound on the duration and the original compact frequency box
determine both the slow-difference constant and a sufficient width. The
threshold for the initial index can still depend on the band bound, the
jump coefficient and the positive section margins. All these estimates
hold at every truncation of one fixed rounded itinerary.
-/

noncomputable section

namespace Kirchhoff.Cascade.Far

set_option linter.concreteInstances false

open Trial Set Filter
open Gluing (Pair)

variable {N J S K : ℕ} {w : ℕ → ℕ} {β E a α κ L U u l m v r : ℝ}
  {Ω : Label → ℝ} {d : Data N w Pair}

abbrev activeMax (a U : ℝ) := 3 * U / 2 * a

/-- This coefficient is fixed using only the original box and a time bound. -/
def slowBound (β E a U u : ℝ) := slow β E (activeMax a U) u U + 1

theorem slowBound_pos (β E a U : ℝ) (hu : 0 < u) :
    0 < slowBound β E a U u := by
  have := slow_pos β E (activeMax a U) hu U
  unfold slowBound
  positivity

/-- The width is determined before either periodic perturbations or the
jump and band constants are known. -/
structure Width [Growth] (β E a α κ L U u : ℝ) (K : ℕ) : Prop where
  positive : 0 < K
  separated : ∀ i j : ℕ, i + K ≤ j → 2 * (U * a ^ i) < L * a ^ j
  uniform : ∀ G : ℝ, 0 ≤ G → ∀ M : ℝ, 0 < M →
    ∀ᶠ J : ℕ in atTop, Uniform β E (activeMax a U) u a α κ L U G M K J

theorem eventually_width [Growth] [Speed a] (E : ℝ) (hβ : 0 < β) (hu : 0 < u) (ha : 1 < a)
    (hα : 0 < α) (hκ : 0 < κ) (hk : κ = Real.log a / 3) (hL : 0 < L) (hU : 0 < U) :
    ∀ᶠ K : ℕ in atTop, Width β E a α κ L U u K := by
  obtain ⟨K₀, _, hsep⟩ := Factors.exists_width ha hL U
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop K₀,
    eventually_uniform E (activeMax a U) hβ hu ha hα hκ hk hL hU] with K hK hk' h
  exact ⟨hK, fun i j hij => hsep i j (by omega), h⟩

theorem eventually_close (hκ : 0 < κ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ j, C * δ κ J j ^ 2 < ε := by
  let D := |C| + 1
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [Gaussian.delta_small hκ
    (show 0 < min 1 (ε / 2 / D) by positivity)] with J hh j
  have hp := Gaussian.delta_pos κ J j
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp (hh j)
  have hc : C ≤ D := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  rw [le_div_iff₀ hd, mul_comm] at hs₂
  exact lt_of_le_of_lt (mul_le_mul hc (sq_le hp.le hs₁) (sq_nonneg _) hd.le)
    (hs₂.trans_lt (half_lt_self hε))

/-- Relative frequencies in the active system before integer rounding. -/
abbrev idealRates (Ω : Label → ℝ) (a : ℝ) (s : Node N w) (i : ↥(activeModes s)) :=
  Ω i.val.val / a ^ gen s

/-- The uniform reference margin and the ideal transverse windows. -/
structure Reference (β E a l u m v r : ℝ) (Ω : Label → ℝ) (d : Data N w Pair)
    (τ : Table N w Pair → Node N w → ℝ) : Prop where
  margin : ∀ s, 2*m^2 ≤ Modal.Mark.margin β E 0 0 (activeMark s) (fun i => d.ref s i.val)
  continuous : ∀ s t, Step s t → ContinuousOn (fun x => τ x s) d.box
  window : ∀ x ∈ d.box, ∀ s t, ∀ st : Step s t,
    TrialArc.Window β E l u v r x st (idealRates Ω a s) (τ x s)

/-- The actual, simultaneous, continuously varying short flights on one
trial box. The ideal and rounded frequencies are kept distinct. -/
def Flights (β E a κ L U l u m v r : ℝ) (J : ℕ) (Ω : Label → ℝ)
    (ω : Mode N → ℝ) (σ : ℕ → ℝ) (d : Data N w Pair)
    (τ time : Table N w Pair → Node N w → ℝ) : Prop :=
  ∀ x ∈ d.box, ∀ s t, Step s t →
    TrialArc.Flight β E (activeMax a U) u m (L/2) v r (δ κ J (gen s)^2) l u
      ω σ x s t (idealRates Ω a s) (τ x s) (time x s)

/-- The two frozen-offset bounds and the coefficient estimate on every
arc. Both estimates are quadratic in the active error scale. -/
def ArcEstimates (β E a κ L U u m : ℝ) (J : ℕ) (Ω : Label → ℝ)
    (ω : Mode N → ℝ) (σ : ℕ → ℝ) (d : Data N w Pair) : Prop :=
  ∀ x ∈ d.box, ∀ s, TrialArc.Bounds β E (activeMax a U) m u (L/2) (δ κ J (gen s)^2)
    ω σ x s (idealRates Ω a s)

/-- One threshold works for all choices of reference data with the given
margins. No trial system has to be matched at this stage. -/
theorem eventually_flights [Growth] [Speed a] (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ)
    (hk : κ = Real.log a / 3) (hβ : 0 < β) (hE : 0 ≤ E)
    (hL : 0 < L) (hU : 0 < U) (hl : 0 ≤ l) (hu : 0 < u)
    (hm : 0 < m) (hv : 0 < v) (hr : 0 < r) :
    ∀ᶠ J : ℕ in atTop, ∀ {N S : ℕ} {w : ℕ → ℕ} {Ω : Label → ℝ}
      {d : Data N w Pair} {τ : Table N w Pair → Node N w → ℝ},
      Real.exp (4 * κ * J) ≤ S →
      ∀ p : Setup β E (activeMax a U) u a α κ L U S J Ω d,
      d.C ≤ slowBound β E a U u → Reference β E a l u m v r Ω d τ →
      let ω := fun i : Mode N => freq (p.rounded.embedding i.val)
      let σ := fun j : ℕ => S * a^j
      ArcEstimates β E a κ L U u m J Ω ω σ d ∧
      ∃ time : Table N w Pair → Node N w → ℝ,
        (∀ s t, Step s t → ContinuousOn (fun x => time x s) d.box) ∧
        Flights β E a κ L U l u m v r J Ω ω σ d τ time := by
  let C := TrialArc.tubeFactor β E (activeMax a U) u m
  filter_upwards [TrialArc.eventually_bounds ha hα hκ hk hβ hE hm hL hU u (slowBound β E a U u),
    eventually_close hκ C (half_pos hv), eventually_close hκ C
      (show 0 < L/2 * (v/2) * r by positivity)] with J hJ hclose hsmall N S w Ω d τ hs p hc h
  let ω := fun i : Mode N => freq (p.rounded.embedding i.val)
  let σ := fun j : ℕ => S * a^j
  have hb : ArcEstimates β E a κ L U u m J Ω ω σ d := by
    intro x hx s
    exact hJ hs p.rounded p.lower p.upper p.steps p.rates p.radii p.delta
      (show 0 ≤ d.α by rw [p.alpha]; exact hα.le)
      ((slow_pos β E (activeMax a U) hu U).le.trans p.slow_le) hc hx s (h.margin s)
  refine ⟨hb, ?_⟩
  exact TrialArc.exists_continuous_flights (η := idealRates Ω a)
    (ε := fun s => δ κ J (gen s)^2) hl le_rfl hv hr.le h.continuous
    (fun x hx s => (hb x hx s).estimates) h.window
    (fun s => (hclose (gen s)).le) (fun s => hsmall (gen s))

/-- One concrete specification of the trial data. The waits and the integer
scale are fixed on the entire itinerary. The omitted label and the endpoint
estimates use only the finite reference table. -/
structure Calibration [Growth] (β E a α κ U u : ℝ) (S J : ℕ) (Ω : Label → ℝ)
    (d : Data N w Pair) : Prop where
  delta : d.δ = δ κ J
  alpha : d.α = α
  radii : d.R = R α J
  rates : d.ρ = Frequencies.ρ S Ω a
  constant : d.C = slowBound β E a U u
  endpoints : d.EndpointBounds

theorem Calibration.setup [Growth] (p : Calibration β E a α κ U u S J Ω d)
    (had : Frequencies.Admissible S Ω)
    (hΩ : ∀ i, L * a ^ i.1 ≤ Ω i ∧ Ω i ≤ U * a ^ i.1)
    (hw : Parameters.Waits K J w) :
    Setup β E (activeMax a U) u a α κ L U S J Ω d := by
  refine ⟨had, fun i => (hΩ i).1, fun i => (hΩ i).2, hw.lower, hw.steps,
    p.delta, p.alpha, p.radii, p.rates, ?_, p.endpoints⟩
  rw [p.constant, slowBound]
  exact le_add_of_nonneg_right zero_le_one

end Kirchhoff.Cascade.Far
