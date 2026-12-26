module

public import Kirchhoff.Gevrey.FixedArcsBounds
public import Kirchhoff.Gevrey.FixedArcsClock

@[expose] public section

/-!
# From fixed-energy matched arcs to one Gevrey breakdown

Only the integer injection and the clock bounds are common to the finite
systems. The counts and the section tables may vary with the cutoff. The
finite-dimensional flow is extended by zero on missing integer frequencies.
The limit uses fixed baseline and fixed energy throughout.

Adapted from Jianuo Xu, `Analysis/TrialApproximation`, `Cascade/ZeroExtension`
and `Analysis/TrialBlowup`, 4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.ArcTable

open Gluing Set Filter
open Gevrey.NearWeights (Lower envelope)
open Gevrey.FarSum (profile profileFactor profile_weight ceilClock profile_clock)
open scoped Topology

variable {N C : ℕ} {w : ℕ → ℕ} {a r U V η l u β E : ℝ} {L : Gevrey.Shift} {J : ℝ}
  {e : Label ↪ ℕ} {H : ℕ → ℝ} {A : ArcTable N w}

/-- No coherence of the auxiliary counts or trials is imposed across
different truncations. The same integer spectra are used throughout. -/
def FixedFamily (e : Label ↪ ℕ) (r a η : ℝ) (H : ℕ → ℝ) (C : ℕ) (l u β E : ℝ) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ w : ℕ → ℕ, FixedWindow H C N w ∧
    ∃ A : ArcTable N w, A.FixedFits e r a η H l u β E

theorem FixedFamily.of_common
    (hw : ∀ m, (w m : ℝ) ∈ Icc (H (m/4)) (H (m/4) + C))
    (h : ∀ N, 0 < N → ∃ A : ArcTable N w, A.FixedFits e r a η H l u β E) :
    FixedFamily e r a η H C l u β E :=
  fun N hN => ⟨w, fun m _ => hw m, h N hN⟩

/-- This step is independent of the choice of a logarithmic clock. -/
theorem fixed_approximation
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hr : 0 < r)
    (hU : 0 < U) (hu : ∀ i, freq (e i) ≤ U * (r * a^i.1)) (hl : 0 < l) (hlu : l ≤ u)
    (hH : ∀ j, 0 < H j) (htime : Summable (fun j => H j * (a⁻¹)^j))
    (hs : FixedSmall η H a β U u)
    (hrapid : ∀ k : ℕ, Summable (fun n => freq n ^ k * envelope e H (amplification β U a u) η n))
    (hsmall : 2 * (∑' n, envelope e H (amplification β U a u) η n ^ 2) ≤ E / 2)
    (hfit : FixedFamily e r a η H C l u β E) :
    ∃ P : FixedTerminal.Approximation β E, P.slot = Frequencies.slot e ∧
      P.lo = fixedLower H a r l ∧ P.hi = fixedUpper H C a r u ∧
      P.A = envelope e H (amplification β U a u) η := by
  have hfit' : ∀ N, ∃ (w : ℕ → ℕ) (A : ArcTable N w),
      A.FixedFits e r a η H l u β E ∧ (0 < N → FixedWindow H C N w) := by
    rintro (_ | N)
    · exact ⟨0, emptyFixed 0 η H, emptyFixed_fits hE.1, fun h => (Nat.lt_irrefl _ h).elim⟩
    · obtain ⟨w, hw, A, hA⟩ := hfit (N+1) (Nat.succ_pos N)
      exact ⟨w, A, hA, fun _ => hw⟩
  choose w A hA hw using hfit'
  let P := fun N => (A N).fixedPlan e r a
  let D := amplification β U a u
  have hD : 0 ≤ D := zero_le_one.trans (amplification_ge ..)
  have henv : ∀ n, 0 ≤ envelope e H D η n := FixedTerminal.nonneg_envelope hD
  refine ⟨{
    hβ := hβ
    hE := hE
    slot := Frequencies.slot e
    X := fun N => ZeroExtension.X e β E (P N)
    V := fun N => ZeroExtension.V e β E (P N)
    d := fun N => genDuration (w N) (P N)
    lo := fixedLower H a r l
    hi := fixedUpper H C a r u
    lo_pos := fixedLower_pos hH ha hr hl
    hi_sum := fixedUpper_summable ha htime C r u
    duration := fun N j hj => (hA N).generation_time
      (hw N (Nat.zero_le j |>.trans_lt hj)) hH ha hr hl hlu hj
    stopped := fun N _ hj => genDuration_zero _ _ hj
    support := fun N t _ hn => ZeroExtension.support e (P N) β E t hn
    dx := fun N => ZeroExtension.dx e (P N) β E (fun _ => rfl)
    dv := ?_
    energy := ?_
    A := envelope e H D η
    nonneg := henv
    rapid := hrapid
    small := hsmall
    passive := fun N _ hj _ ht _ hn => ZeroExtension.passive e (P N) β E henv
      ((hA N).generation_passive hβ hE ha hr hU hu hs hj ht) hn
    terminal := ?_
  }, rfl, rfl, rfl, rfl⟩
  · intro N t n
    have h := ZeroExtension.dv e (P N) β E (fun _ => rfl) t n
    rw [show (P N).B = 0 from fixedPlan_B .., sub_zero] at h
    exact h
  · intro N t
    rw [modalEnergy, ZeroExtension.strain_X, ZeroExtension.strain_V]
    exact (hA N).energy t
  · intro N n hn
    rw [genDuration_start (w N) (P N) le_rfl]
    exact ZeroExtension.terminal e (P N) ((A N).fixedPlan_last e r a) (hA N).initial_margin
      (hA N).matched ((hA N).terminal_cap U) hn

/-- Uniform threshold before choosing the window width, integer scale,
injection and finite matched solutions. Only the lower clock and summability
of physical durations constrain H. -/
theorem eventually_fixed_strengthened
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hL : 0 < L.x) (hU : 0 < U)
    (hη : 0 < η) (hl : 0 < l) (hlu : l ≤ u) :
    ∀ᶠ J : ℝ in atTop, ∀ H : ℕ → ℝ, Lower a L J H →
      Summable (fun j => H j * (a⁻¹)^j) →
      ∀ (C : ℕ) (r : ℝ), 0 < r → ∀ e : Label ↪ ℕ,
      (∀ i : Label, freq (e i) ≤ U * (r * a^i.1)) →
      FixedFamily e r a η H C l u β E → FixedTerminal.Strengthened β E := by
  let D := amplification β U a u
  have hD : 0 ≤ D := zero_le_one.trans (amplification_ge ..)
  filter_upwards [eventually_fixed_small ha hL hη hβ.1 U u,
    FixedTerminal.small_envelope ha hL hη hE.1 D] with J hs hm H h htime C r hr e hu hfit
  have hupper (i : Label) : freq (e i) ≤ U * r * a ^ i.1 := by
    rw [mul_assoc]
    exact hu i
  have hH (j : ℕ) : 0 < H j :=
    (mul_pos (pow_pos (zero_lt_one.trans ha) j) ((profile_weight ha hL).positive j)).trans_le
      (h.base j)
  have hrapid := FixedTerminal.rapid_envelope h hη (mul_pos hU hr) hupper hD
  obtain ⟨P, _, _, _, hA⟩ := fixed_approximation hβ hE ha hr hU hu hl hlu hH htime
    (hs H h) hrapid (hm H h e) hfit
  exact P.strengthened_of_lower (C := D) h hη (mul_pos hU hr) hupper
    (Eventually.of_forall fun n => (congrFun hA n).le)

/-- In particular, take the integer ceiling of J² aʲ (L/(L+j))ᵖ. -/
theorem eventually_fixed_ceil
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hL : 0 < L.x) (hU : 0 < U)
    (hη : 0 < η) (hl : 0 < l) (hlu : l ≤ u) :
    ∀ᶠ J : ℝ in atTop, ∀ (C : ℕ) (r : ℝ), 0 < r → ∀ e : Label ↪ ℕ,
      (∀ i : Label, freq (e i) ≤ U * (r * a^i.1)) →
      FixedFamily e r a η (ceilClock a J (profile L)) C l u β E →
      FixedTerminal.Strengthened β E := by
  filter_upwards [eventually_ge_atTop (profileFactor a L),
    eventually_fixed_strengthened hβ hE ha hL hU hη hl hlu] with J hJ h
  have hc := profile_clock ha hL hJ
  exact h _ (Gevrey.NearWeights.lower_of_clock ha hL hc)
    (hc.duration_summable (profile_weight ha hL)).1

/-- Interface with the original integer frequency rounding, retaining the
two-sided ideal bounds. The lower spectral bound is not needed for escape. -/
theorem eventually_fixed_rounded
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hL : 0 < L.x) (hU : 0 < U)
    (hη : 0 < η) (hl : 0 < l) (hlu : l ≤ u) :
    ∀ᶠ J : ℝ in atTop, ∀ (C R : ℕ) (Ω : Label → ℝ) (h : Frequencies.Admissible R Ω),
      (∀ i : Label, V * a^i.1 ≤ Ω i ∧ Ω i ≤ U * a^i.1) →
      FixedFamily h.embedding R a η (ceilClock a J (profile L)) C l u β E →
      FixedTerminal.Strengthened β E := by
  filter_upwards [eventually_fixed_ceil hβ hE ha hL (show 0 < 3 * U / 2 by positivity)
    hη hl hlu] with J hJ C R Ω h hΩ hfit
  refine hJ C R (Nat.cast_pos.mpr h.pos) h.embedding ?_ hfit
  intro i
  rw [h.freq_embedding]
  exact (h.shape i (hΩ i).1 (hΩ i).2).2

theorem eventually_fixed_g2
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hL : 0 < L.x) (hU : 0 < U)
    (hη : 0 < η) (hl : 0 < l) (hlu : l ≤ u) :
    ∀ᶠ J : ℕ in atTop, ∀ (C R : ℕ) (Ω : Label → ℝ) (h : Frequencies.Admissible R Ω),
      (∀ i : Label, V * a^i.1 ≤ Ω i ∧ Ω i ≤ U * a^i.1) →
      FixedFamily h.embedding R a η (ceilClock a J (profile L)) C l u β E → G2 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_fixed_rounded (V := V) hβ hE ha hL hU hη hl hlu)] with J hJ C R Ω h hΩ hfit
  exact (hJ C R Ω h hΩ hfit).g2

#print axioms fixed_approximation
#print axioms eventually_fixed_strengthened
#print axioms eventually_fixed_rounded
#print axioms eventually_fixed_g2

end Kirchhoff.Cascade.Trial.ArcTable
