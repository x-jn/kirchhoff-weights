module

public import Kirchhoff.Gevrey.NecessaryCoeff
public import Kirchhoff.Gevrey.NecessarySpectrum
public import Kirchhoff.Gevrey.NecessaryModal
public import Kirchhoff.Gevrey.NecessaryBootstrap
public import Kirchhoff.Gevrey.NecessaryODE
public import Kirchhoff.Gevrey.NecessaryLimsup

@[expose] public section

/-!
# A necessary blowup rate for any smooth physical solution

The lower bounds are stated using eventual and frequent inequalities,
so they allow an infinite lower or upper limit. The Fourier splitting
argument is independent of the schedule and of the construction.
-/

noncomputable section
namespace Kirchhoff.Necessary

open Real Set Filter
open scoped Topology

variable {T s r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

section
attribute [local instance] Kirchhoff.numeralTwo

def massSq (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  normSq (1/2) (velocity u t) + normSq 1 (u t)

end

def M (u : ℝ → ℝ → ℝ) (t : ℝ) := √(massSq u t)

def I (T : ℝ) (u : ℝ → ℝ → ℝ) (h : ℝ) := ∫ v in (0:ℝ)..(T-h), massSq u v

def unbounded (T : ℝ) (u : ℝ → ℝ → ℝ) :=
  ∀ A : ℝ, ∃ t ∈ Ico 0 T, A < M u t

theorem valid (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T) : (Flow.physical T u).Valid T :=
  ⟨Flow.physical_coefficient hu, Flow.physical_spectrum hu, hT⟩

/-- The two-time estimate retains the endpoint constant and the exact
coefficient of the last short interval. The bounds hold also for modes
which vanish identically. -/
theorem two_time (hu : SmoothSolution u T u₀ u₁) {h t : ℝ}
    (hh : 0 < h) (hhT : h < T) (n : ℕ) (ht : t ∈ Ico 0 T) :
    let X := Flow.physical T u
    X.e n t ≤ X.C * X.e n 0 * Real.exp
      ((|X.b 0| + I T u h) / freq n + (X.C-1) * freq n * h) :=
  (valid hu (hh.trans hhT)).two_time hh hhT n ht

/-- A lower bound for the integral lower limit and for the pointwise
upper limit, with all constants in physical time. -/
theorem growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hs : 1 < s) (hr : 0 < r) (hw : GevreyData s r u₀ u₁) (hm : unbounded T u) :
    let B := threshold (doubledEnergy u 0) s r
    0 < B ∧
    (∀ b : ℝ, b < B → ∀ᶠ h in 𝓝[>] (0:ℝ), b ≤ h ^ exponent s * I T u h) ∧
    (∀ b : ℝ, b < √(exponent s * B) →
      ∃ᶠ h in 𝓝[>] (0:ℝ), b < h ^ power s * M u (T-h)) := by
  let X := Flow.physical T u
  have hv : X.Valid T := valid hu hT
  have hE := hv.E_pos hm
  have hg := hv.growth hs hr hm (Flow.physical_weighted_of_data hu hw) hv.mode_bound
  have hi := hv.integral_threshold hs hr hE hg
  have hp := hv.point_threshold hs hr hE hi
  have hx : 1 < power s := (one_lt_div (sub_pos.mpr hs)).mpr (by linarith)
  have hk : 0 < exponent s := by unfold exponent; linarith
  refine ⟨?_, fun b hb => ?_, fun b hb => ?_⟩
  · change 0 < threshold X.E s r
    unfold threshold
    positivity
  · exact Flow.remaining_eventually (T := T) (P := fun h t => b ≤ h ^ exponent s * X.F t)
      (hi b hb)
  · exact Flow.remaining_frequently (T := T) (P := fun h t => b < h ^ power s * X.M t)
      (hp b hb)

/-- In particular the scaled mass is frequently bounded away from zero. -/
theorem positive_limsup (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hs : 1 < s) (hr : 0 < r) (hw : GevreyData s r u₀ u₁) (hm : unbounded T u) :
    ∃ b : ℝ, 0 < b ∧ ∃ᶠ h in 𝓝[>] (0:ℝ), b < h ^ (s / (s-1)) * M u (T-h) := by
  obtain ⟨hB, _, hp⟩ := growth hu hT hs hr hw hm
  have hx : 1 < power s := (one_lt_div (sub_pos.mpr hs)).mpr (by linarith)
  have hk : 0 < exponent s := by unfold exponent; linarith
  have hp' := Real.sqrt_pos.mpr (mul_pos hk hB)
  exact ⟨_, half_pos hp', hp _ (half_lt_self hp')⟩

/-- A single singular solution with data in every Gevrey order above
one has unbounded rescaled mass at every positive power. -/
theorem every_power (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : ∀ s : ℝ, 1 < s → ∃ r : ℝ, 0 < r ∧ GevreyData s r u₀ u₁)
    (hm : unbounded T u) (m : ℝ) (hm' : 0 < m) (b : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), b < h ^ m * M u (T-h) := by
  let X := Flow.physical T u
  have hv : X.Valid T := valid hu hT
  have hE := hv.E_pos hm
  apply Flow.remaining_frequently (T := T) (P := fun h t => b < h ^ m * X.M t)
  apply hv.every_power hE _ m hm' b
  intro s hs
  obtain ⟨r,hr,hd⟩ := hw s hs
  have hg := hv.growth hs hr hm (Flow.physical_weighted_of_data hu hd) hv.mode_bound
  exact ⟨r,hr,hv.point_threshold hs hr hE (hv.integral_threshold hs hr hE hg)⟩

#print axioms two_time
#print axioms growth
#print axioms positive_limsup
#print axioms every_power

end Kirchhoff.Necessary
