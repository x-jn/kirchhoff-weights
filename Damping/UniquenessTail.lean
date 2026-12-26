module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# An obstruction to a terminal trace on an arbitrary spectrum

Here x is the spectral representation of A^(1/2)u, and v is that of u'.
Neither an eigenbasis nor a countable decomposition of the measure is used.
Convergence to a fixed trace forces the high-frequency mass to become
uniformly small. A separate argument controls every positive-order norm.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

variable {E Y : Type*} [NormedAddCommGroup E] [MeasurableSpace Y]
  {ν : Measure Y} {ω : Y → ℝ} {x v : ℝ → Y → E} {T : ℝ}

/-- Energy-space density, with x already multiplied by the frequency. -/
def mass (X V : Y → E) (y : Y) : ℝ := ‖X y‖ ^ 2 + ‖V y‖ ^ 2

omit [MeasurableSpace Y] in
theorem mass_nonneg (X V : Y → E) (y : Y) : 0 ≤ mass X V y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Uniformly positive mass above each fixed spectral cutoff, on a whole
left neighbourhood depending on the cutoff. -/
def Escapes (ν : Measure Y) (ω : Y → ℝ) (T : ℝ) (x v : ℝ → Y → E) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ R : ℝ, 1 ≤ R → ∀ᶠ t in 𝓝[<] T,
    d ≤ ∫ y in {y | R ≤ ω y}, mass (x t) (v t) y ∂ν

/-- Strong convergence in the energy coordinates. Every integral occurring
in the limit is finite on a neighbourhood of the endpoint. -/
def HasTrace (ν : Measure Y) (T : ℝ) (x v : ℝ → Y → E) (X V : Y → E) : Prop :=
  Integrable (mass X V) ν ∧
  (∀ᶠ t in 𝓝[<] T, Integrable (mass (x t - X) (v t - V)) ν) ∧
  Tendsto (fun t => ∫ y, mass (x t - X) (v t - V) y ∂ν) (𝓝[<] T) (𝓝 0)

/-- The squared energy at order b, for λ the frequency of √A. -/
def higher (ω : Y → ℝ) (b : ℝ) (X V : Y → E) (y : Y) : ℝ :=
  ω y ^ (4 * b) * mass X V y

private theorem split_sq (u w : E) : ‖u‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖u - w‖ ^ 2 := by
  have h : ‖u‖ ≤ ‖u - w‖ + ‖w‖ := by simpa using norm_add_le (u - w) w
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖u - w‖ - ‖w‖)]

omit [MeasurableSpace Y] in
theorem presplit (x v X V : Y → E) (y : Y) :
    mass x v y ≤ 2 * mass X V y + 2 * mass (x - X) (v - V) y := by
  simp only [mass, Pi.sub_apply]
  linarith only [split_sq (x y) (X y), split_sq (v y) (V y)]

theorem vanishing_tail (hω : Measurable ω) {f : Y → ℝ} (hf : Integrable f ν) :
    Tendsto (fun R : ℝ => ∫ y in {y | R ≤ ω y}, f y ∂ν) atTop (𝓝 0) := by
  let S := fun R : ℝ => {y | R ≤ ω y}
  have hm (R : ℝ) : MeasurableSet (S R) := measurableSet_le measurable_const hω
  have ha : Antitone S := fun _ _ h _ hy => h.trans hy
  have hem : (⋂ R, S R) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact (lt_add_one (ω y)).not_ge (mem_iInter.mp hy (ω y + 1))
  have h := tendsto_setIntegral_of_antitone hm ha ⟨0, hf.integrableOn⟩
  rw [hem, setIntegral_empty] at h
  exact h

theorem HasTrace.small_tail {X V : Y → E} (h : HasTrace ν T x v X V)
    (hω : Measurable ω) (hm : ∀ᶠ t in 𝓝[<] T, Integrable (mass (x t) (v t)) ν)
    {d : ℝ} (hd : 0 < d) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ t in 𝓝[<] T,
      (∫ y in {y | R ≤ ω y}, mass (x t) (v t) y ∂ν) < d := by
  obtain ⟨hX, hdiff, hlim⟩ := h
  have hδ : 0 < d / 4 := by positivity
  obtain ⟨R, hR, hcut⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((vanishing_tail hω hX).eventually (gt_mem_nhds hδ))).exists
  refine ⟨R, hR, ?_⟩
  filter_upwards [hm, hdiff, hlim.eventually (gt_mem_nhds hδ)] with t hi hdi hsmall
  let S := {y | R ≤ ω y}
  let f := mass (x t - X) (v t - V)
  have hdS : Integrable f (ν.restrict S) := hdi.integrableOn
  have hXS : Integrable (mass X V) (ν.restrict S) := hX.integrableOn
  have hd' : (∫ y in S, f y ∂ν) ≤ ∫ y, f y ∂ν :=
    setIntegral_le_integral hdi (Eventually.of_forall (mass_nonneg _ _))
  calc
    _ ≤ ∫ y in S, 2 * mass X V y + 2 * f y ∂ν :=
      integral_mono hi.integrableOn ((hXS.const_mul 2).add (hdS.const_mul 2)) (presplit _ _ _ _)
    _ = 2 * (∫ y in S, mass X V y ∂ν) + 2 * ∫ y in S, f y ∂ν := by
      rw [integral_add (hXS.const_mul 2) (hdS.const_mul 2), integral_const_mul, integral_const_mul]
    _ < d := by
      change (∫ y in S, mass X V y ∂ν) < d / 4 at hcut
      change (∫ y, f y ∂ν) < d / 4 at hsmall
      linarith only [hcut, hsmall, hd']

theorem Escapes.no_trace (he : Escapes ν ω T x v) (hω : Measurable ω)
    (hm : ∀ᶠ t in 𝓝[<] T, Integrable (mass (x t) (v t)) ν)
    (X V : Y → E) : ¬ HasTrace ν T x v X V := by
  rintro h
  obtain ⟨d, hd, high⟩ := he
  obtain ⟨R, hR, hsmall⟩ := h.small_tail hω hm hd
  obtain ⟨_, hlo, hhi⟩ := (hsmall.and (high R hR)).exists
  exact hlo.not_ge hhi

/-- Blow-up is a full left limit. This uses only the positive lower
frequency on the moving tails, with no lower spectral gap globally. -/
theorem Escapes.full_limit (he : Escapes ν ω T x v) (hω : Measurable ω)
    (hω₀ : ∀ y, 0 ≤ ω y)
    (hm : ∀ᶠ t in 𝓝[<] T, Integrable (mass (x t) (v t)) ν)
    {b : ℝ} (hb : 0 < b)
    (hh : ∀ᶠ t in 𝓝[<] T, Integrable (higher ω b (x t) (v t)) ν) :
    Tendsto (fun t => ∫ y, higher ω b (x t) (v t) y ∂ν) (𝓝[<] T) atTop := by
  obtain ⟨d, hd, high⟩ := he
  refine tendsto_atTop.mpr fun L => ?_
  have hb' : 0 < 4 * b := by positivity
  have hpow := (tendsto_rpow_atTop hb').atTop_mul_const hd
  obtain ⟨R, hR, hp⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hpow.eventually (eventually_ge_atTop L))).exists
  have hR₀ := zero_le_one.trans hR
  let S := {y | R ≤ ω y}
  have hS : MeasurableSet S := measurableSet_le measurable_const hω
  filter_upwards [hm, hh, high R hR] with t hi hhi hmass
  calc
    _ ≤ R ^ (4 * b) * d := hp
    _ ≤ R ^ (4 * b) * ∫ y in S, mass (x t) (v t) y ∂ν :=
      mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hR₀ _)
    _ ≤ ∫ y in S, higher ω b (x t) (v t) y ∂ν := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hi.const_mul _).integrableOn hhi.integrableOn hS
        (fun y hy => mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hR₀ hy hb'.le) (mass_nonneg _ _ y))
    _ ≤ _ := setIntegral_le_integral hhi (Eventually.of_forall fun y =>
      mul_nonneg (Real.rpow_nonneg (hω₀ y) _) (mass_nonneg _ _ y))

end Damping.SpectralTail
