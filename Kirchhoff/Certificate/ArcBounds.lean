module

public import Kirchhoff.Certificate.PhysicalReturn
public import Kirchhoff.Slow.Coordinates
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Uniform prevention of a vanishing pair on planar flights

For a mode of frequency h, the derivative of the squared phase length
is 2h(1-c)xv. At the fixed energy the factor |1-c| is at most one. Thus
the squared length loses at most a factor exp(4|t|) on a flight. Both
candidate duplicated pairs use the same margin, independently of the
two-sided word itinerary.
-/

noncomputable section

open Real Set
open Kirchhoff.Slow

namespace Kirchhoff.Certificate.Physical

/-- The normalized pair for either choice of the duplicated mode. -/
def phasePair (k : Fin 2) (w : Point × ℝ) : ℝ × ℝ :=
  ((path w.1 w.2).1 k, (path w.1 w.2).2 k)

/-- Lower bound for a squared phase length over an interval of radius L. -/
def phaseMargin (L : ℝ) : ℝ := (1 / 10) ^ 2 / exp (4 * L)

theorem phaseMargin_pos (L : ℝ) : 0 < phaseMargin L := by
  unfold phaseMargin
  positivity

variable {i : Fin 91} {full : Bool} {z : Point} {t L : ℝ}

theorem phase_sq_initial (hz : Section.InBox i full z.1 z.2) (k : Fin 2) :
    (1 / 10 : ℝ) ^ 2 < Coordinates.sq (phasePair k (z, 0)) := by
  have hk := hz.passive_det k
  rw [phasePair, path_zero, initial, Coordinates.sq]
  fin_cases k
  · change (1 / 10 : ℝ) ^ 2 < Section.x z.1 z.2 ^ 2 + 0 ^ 2
    rw [zero_pow (by decide : 2 ≠ 0), add_zero, sq_lt_sq,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    simpa [Section.phase, Section.passive] using hk
  · exact hz.high_pair

/-- Derivative of the squared length, with no division by a coordinate. -/
theorem hasDerivAt_phase_sq (z : Point) (k : Fin 2) (t : ℝ) :
    HasDerivAt (fun s => Coordinates.sq (phasePair k (z, s)))
      (frequencies k * (1 - c (z, t)) *
        (2 * (path z t).1 k * (path z t).2 k)) t := by
  obtain ⟨hx, hv⟩ := Modal.hasDerivAt_field_iff.mp (path_deriv z t)
  apply (((hx k).fun_pow 2).fun_add ((hv k).fun_pow 2)).congr_deriv
  simp only [c, G, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem phase_sq_deriv_bound_of_mem (hz : z ∈ domain) (k : Fin 2) (t : ℝ) :
    |deriv (fun s => Coordinates.sq (phasePair k (z, s))) t| ≤
      4 * Coordinates.sq (phasePair k (z, t)) := by
  have hh : |frequencies k| ≤ 4 := by fin_cases k <;> norm_num [frequencies]
  have hc : |1 - c (z, t)| ≤ 1 := by
    have he := (Modal.energy_flow (1 / 2000) frequencies (initial z) t).trans
      (initial_energy_of_pos (z := z) hz)
    have hi : p (z, t) ^ 2 + v (z, t) ^ 2 + 1 / 2000 * (x (z, t) ^ 2 + y (z, t) ^ 2) +
        (x (z, t) ^ 2 + y (z, t) ^ 2) ^ 2 / 2 = 1001 / 2000 := by
      simpa only [Modal.energy, Fin.sum_univ_two, x, y, p, v, G, path] using he
    rw [c_eq]
    obtain ⟨hc, hc'⟩ := (FirstReturn.energy_bounds hi).2.1
    rw [abs_le]
    constructor <;> linarith
  have hv (x v : ℝ) : |2 * x * v| ≤ x ^ 2 + v ^ 2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (x + v), sq_nonneg (x - v)]
  rw [(hasDerivAt_phase_sq z k t).deriv, abs_mul, abs_mul]
  apply mul_le_mul _ (hv _ _) (abs_nonneg _) (by norm_num)
  exact (mul_le_mul hh hc (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem phase_sq_deriv_bound (hz : Section.InBox i full z.1 z.2) (k : Fin 2) (t : ℝ) :
    |deriv (fun s => Coordinates.sq (phasePair k (z, s))) t| ≤
      4 * Coordinates.sq (phasePair k (z, t)) :=
  phase_sq_deriv_bound_of_mem (z := z) hz.x_pos k t

/-- An integrating factor argument works in both time directions. -/
private theorem integrating_factor (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hd : ∀ t, |deriv f t| ≤ 4 * f t) (t : ℝ) : f 0 ≤ exp (4 * |t|) * f t := by
  have he (r t : ℝ) :
      HasDerivAt (fun s => exp (r * s) * f s) (exp (r * t) * (r * f t + deriv f t)) t := by
    apply (((hasDerivAt_id' t).const_mul r).exp.fun_mul (hf t).hasDerivAt).congr_deriv
    ring
  rcases le_total 0 t with ht | ht
  · have hh : Monotone (fun s => exp (4 * s) * f s) := by
      apply monotone_of_deriv_nonneg (fun s => (he 4 s).differentiableAt)
      intro s
      rw [(he 4 s).deriv]
      apply mul_nonneg (exp_pos _).le
      linarith only [(abs_le.mp (hd s)).1]
    simpa [abs_of_nonneg ht] using hh ht
  · have hh : Antitone (fun s => exp (-4 * s) * f s) := by
      apply antitone_of_deriv_nonpos (fun s => (he (-4) s).differentiableAt)
      intro s
      rw [(he (-4) s).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      linarith only [(abs_le.mp (hd s)).2]
    simpa [abs_of_nonpos ht] using hh ht

/-- The open section beyond the closed boxes also has no zero pair, provided
both pairs are nonzero on entry. -/
theorem phase_sq_pos_of_mem (hz : z ∈ domain) (hq : 0 < Coordinates.sq z)
    (k : Fin 2) (t : ℝ) : 0 < Coordinates.sq (phasePair k (z, t)) := by
  have hi : 0 < Coordinates.sq (phasePair k (z, 0)) := by
    rw [phasePair, path_zero, initial]
    fin_cases k
    · change 0 < Certificate.Section.x z.1 z.2 ^ 2 + (0 : ℝ) ^ 2
      exact add_pos_of_pos_of_nonneg (pow_pos hz _) (sq_nonneg _)
    · exact hq
  have hh := integrating_factor (fun s => Coordinates.sq (phasePair k (z, s)))
    (fun s => (hasDerivAt_phase_sq z k s).differentiableAt)
    (phase_sq_deriv_bound_of_mem hz k) t
  exact pos_of_mul_pos_right (hi.trans_le hh) (exp_pos _).le

theorem phase_sq_lower (hz : Section.InBox i full z.1 z.2) (k : Fin 2) (ht : |t| ≤ L) :
    phaseMargin L < Coordinates.sq (phasePair k (z, t)) := by
  have hh := integrating_factor (fun s => Coordinates.sq (phasePair k (z, s)))
    (fun s => (hasDerivAt_phase_sq z k s).differentiableAt) (phase_sq_deriv_bound hz k) t
  unfold phaseMargin
  apply (div_lt_iff₀ (exp_pos _)).mpr
  rw [mul_comm]
  exact ((phase_sq_initial hz k).trans_le hh).trans_le
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [ht]))
      (Coordinates.sq_nonneg _))

theorem phase_sq_ne (hz : Section.InBox i full z.1 z.2) (k : Fin 2) (t : ℝ) :
    Coordinates.sq (phasePair k (z, t)) ≠ 0 :=
  ((phaseMargin_pos |t|).trans (phase_sq_lower hz k (le_refl |t|))).ne'

theorem phasePair_ne (hz : Section.InBox i full z.1 z.2) (k : Fin 2) (t : ℝ) :
    phasePair k (z, t) ≠ 0 :=
  (Coordinates.sq_pos_iff _).mp ((phaseMargin_pos |t|).trans (phase_sq_lower hz k le_rfl))

theorem phasePair_continuousAt (hz : Section.InBox i full z.1 z.2) (k : Fin 2) (t : ℝ) :
    ContinuousAt (phasePair k) (z, t) :=
  ((contDiffAt_pi.mp (G_smooth hz t).fst k).prodMk
    (contDiffAt_pi.mp (G_smooth hz t).snd k)).continuousAt

def inputBox (i : Fin 91) : Set Point := {z | Section.InBox i true z.1 z.2}

theorem compact_inputBox (i : Fin 91) : IsCompact (inputBox i) := by
  have he : inputBox i = Metric.closedBall (Section.center i) Section.radius := by
    ext z
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    exact ⟨fun h => ⟨h.y_dist, h.v_dist⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [he]
  exact isCompact_closedBall _ _

/-- All planar reference pairs on a bounded time interval, for every
input box and either candidate mode. -/
def phaseSet (L : ℝ) : Set (ℝ × ℝ) :=
  ⋃ i : Fin 91, ⋃ k : Fin 2, phasePair k '' (inputBox i ×ˢ Icc (-L) L)

theorem mem_phaseSet {q : ℝ × ℝ} :
    q ∈ phaseSet L ↔ ∃ (i : Fin 91) (k : Fin 2) (z : Point) (t : ℝ),
      Section.InBox i true z.1 z.2 ∧ |t| ≤ L ∧ phasePair k (z, t) = q := by
  simp only [phaseSet, mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, k, ⟨z, t⟩, ⟨hz, ht⟩, he⟩
    exact ⟨i, k, z, t, hz, abs_le.mpr ht, he⟩
  · rintro ⟨i, k, z, t, hz, ht, he⟩
    exact ⟨i, k, (z, t), ⟨hz, abs_le.mp ht⟩, he⟩

theorem compact_phaseSet (L : ℝ) : IsCompact (phaseSet L) := by
  apply isCompact_iUnion
  intro i
  apply isCompact_iUnion
  intro k
  apply ((compact_inputBox i).prod isCompact_Icc).image_of_continuousOn
  rintro ⟨z, t⟩ ⟨hz, _⟩
  exact (phasePair_continuousAt (i := i) (full := true) (z := z) hz k t).continuousWithinAt

theorem phaseSet_lower {q : ℝ × ℝ} (hq : q ∈ phaseSet L) :
    phaseMargin L < Coordinates.sq q := by
  obtain ⟨i, k, z, t, hz, ht, rfl⟩ := mem_phaseSet.mp hq
  exact phase_sq_lower hz k ht

theorem phaseSet_ne {q : ℝ × ℝ} (hq : q ∈ phaseSet L) : q ≠ 0 :=
  (Coordinates.sq_pos_iff q).mp ((phaseMargin_pos L).trans (phaseSet_lower hq))

/-- A single detuning interval suffices on a bounded slow strip. The angle
is unrestricted because each chart is centered at that angle. -/
theorem phaseSet_chart (L M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
      ∀ q ∈ phaseSet L, ∀ θ ℓ : ℝ, |ℓ| ≤ M →
        (q, θ, ℓ) ∈ Coordinates.source ε θ := by
  have hm : 0 < |M| + 1 := by positivity
  refine ⟨phaseMargin L / (|M| + 1), div_pos (phaseMargin_pos L) hm, ?_⟩
  intro ε hε q hq θ ℓ hℓ
  have hs := phaseSet_lower hq
  have hp := (phaseMargin_pos L).trans hs
  have hsmall : |ε * ℓ| < Coordinates.sq q := by
    rw [abs_mul]
    have hbound : |ℓ| ≤ |M| + 1 := by linarith only [le_abs_self M, hℓ]
    exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg ε)).trans_lt
      (((lt_div_iff₀ hm).mp hε).trans hs)
  apply Coordinates.mem_source (z := (q, θ, ℓ))
  change Coordinates.sq (Coordinates.aux ε q ℓ) < Coordinates.sq q
  rw [Coordinates.sq_aux, div_lt_iff₀ hp, ← sq, sq_lt_sq, abs_of_pos hp]
  exact hsmall

private theorem bracket_bound {u t s : ℝ} (ht : t ∈ Icc 0 u)
    (hu : u < s + 1 / 128) (hs : s < 4) : |t| ≤ 401 / 100 := by
  rw [abs_of_nonneg ht.1]
  linarith only [ht.2, hu, hs]

set_option maxRecDepth 4096 in
/-- On a certified bracket the numerical time horizon in the paper
suffices, including the correction to the nominal time. -/
theorem phase_sq_window (hz : Section.InBox i full z.1 z.2) (k : Fin 2)
    (hT : time z < Section.trial i + 1 / 128) (ht : t ∈ Icc 0 (time z)) :
    phaseMargin (401 / 100) < Coordinates.sq (phasePair k (z, t)) := by
  exact phase_sq_lower hz k (bracket_bound (s := Section.trial i) ht hT (Section.trial_bounds i).2)

def allBoxes : Set Point := ⋃ i : Fin 91, inputBox i

theorem compact_allBoxes : IsCompact allBoxes := isCompact_iUnion compact_inputBox

theorem mem_allBoxes : z ∈ allBoxes ↔ ∃ i : Fin 91, Section.InBox i true z.1 z.2 :=
  mem_iUnion

theorem nonempty_allBoxes : allBoxes.Nonempty :=
  ⟨Section.center 0, mem_allBoxes.mpr ⟨0, Section.center_inBox 0 true⟩⟩

theorem time_continuousOn : ContinuousOn time allBoxes := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_allBoxes.mp hz
  exact (time_smooth hi).1.continuousAt.continuousWithinAt

/-- Compactness also supplies common lower and upper bounds independently
of the numerical brackets. -/
theorem uniform_times : ∃ m M : ℝ, 0 < m ∧ ∀ z ∈ allBoxes, time z ∈ Icc m M := by
  obtain ⟨a, ha, hmin⟩ :=
    compact_allBoxes.exists_isMinOn nonempty_allBoxes time_continuousOn
  obtain ⟨b, _, hmax⟩ :=
    compact_allBoxes.exists_isMaxOn nonempty_allBoxes time_continuousOn
  obtain ⟨i, hi⟩ := mem_allBoxes.mp ha
  exact ⟨time a, time b, (time_spec hi).1, fun _ hz => ⟨hmin hz, hmax hz⟩⟩

/-- The set of all actual flights, including both endpoints. -/
def flightDomain : Set (Point × ℝ) :=
  {w | w.1 ∈ allBoxes ∧ w.2 ∈ Icc 0 (time w.1)}

theorem compact_flightDomain : IsCompact flightDomain := by
  let F : Point × ℝ → Point × ℝ := fun w => (w.1, time w.1 * w.2)
  have he : flightDomain = F '' (allBoxes ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨z, s⟩
    constructor
    · rintro ⟨hz, hs, hT⟩
      obtain ⟨i, hi⟩ := mem_allBoxes.mp hz
      have hp := (time_spec hi).1
      refine ⟨(z, s / time z), ⟨hz, div_nonneg hs hp.le, (div_le_one hp).mpr hT⟩, ?_⟩
      exact Prod.ext rfl (mul_div_cancel₀ s hp.ne')
    · rintro ⟨⟨a, r⟩, ⟨ha, hr, hr'⟩, h⟩
      change (a, time a * r) = (z, s) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨i, hi⟩ := mem_allBoxes.mp ha
      have hp := (time_spec hi).1
      exact ⟨ha, mul_nonneg hp.le hr, mul_le_of_le_one_right hp.le hr'⟩
  rw [he]
  apply (compact_allBoxes.prod isCompact_Icc).image_of_continuousOn
  rintro ⟨a, r⟩ ⟨ha, _⟩
  obtain ⟨i, hi⟩ := mem_allBoxes.mp ha
  have hc : ContinuousAt (fun w : Point × ℝ => time w.1) (a, r) :=
    (time_smooth hi).1.continuousAt.comp continuousAt_fst
  exact (continuousAt_fst.prodMk (hc.mul continuousAt_snd)).continuousWithinAt

/-- A single compact reference set for either choice of duplicated mode. -/
def referencePairs : Set (ℝ × ℝ) := ⋃ k : Fin 2, phasePair k '' flightDomain

theorem mem_referencePairs {q : ℝ × ℝ} :
    q ∈ referencePairs ↔ ∃ (k : Fin 2) (z : Point) (t : ℝ),
      z ∈ allBoxes ∧ t ∈ Icc 0 (time z) ∧ phasePair k (z, t) = q := by
  simp only [referencePairs, mem_iUnion, mem_image]
  constructor
  · rintro ⟨k, ⟨z, t⟩, ⟨hz, ht⟩, he⟩
    exact ⟨k, z, t, hz, ht, he⟩
  · rintro ⟨k, z, t, hz, ht, he⟩
    exact ⟨k, (z, t), ⟨hz, ht⟩, he⟩

theorem compact_referencePairs : IsCompact referencePairs := by
  apply isCompact_iUnion
  intro k
  apply compact_flightDomain.image_of_continuousOn
  rintro ⟨z, t⟩ ⟨hz, _⟩
  obtain ⟨i, hi⟩ := mem_allBoxes.mp hz
  exact (phasePair_continuousAt hi k t).continuousWithinAt

theorem referencePairs_subset : ∃ L, referencePairs ⊆ phaseSet L := by
  obtain ⟨_, L, _, ht⟩ := uniform_times
  refine ⟨L, ?_⟩
  intro q hq
  obtain ⟨k, z, t, hz, hs, rfl⟩ := mem_referencePairs.mp hq
  obtain ⟨i, hi⟩ := mem_allBoxes.mp hz
  refine mem_phaseSet.mpr ⟨i, k, z, t, hi, ?_, rfl⟩
  rw [abs_of_nonneg hs.1]
  exact hs.2.trans (ht z hz).2

theorem uniform_phase_sq : ∃ d : ℝ, 0 < d ∧ ∀ q ∈ referencePairs, d < Coordinates.sq q := by
  obtain ⟨L, hs⟩ := referencePairs_subset
  exact ⟨phaseMargin L, phaseMargin_pos L, fun _ hq => phaseSet_lower (hs hq)⟩

theorem uniform_chart (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
      ∀ q ∈ referencePairs, ∀ θ ℓ : ℝ, |ℓ| ≤ M →
        (q, θ, ℓ) ∈ Coordinates.source ε θ := by
  obtain ⟨L, hs⟩ := referencePairs_subset
  obtain ⟨δ, hδ, hh⟩ := phaseSet_chart L M
  exact ⟨δ, hδ, fun ε hε q hq => hh ε hε q (hs hq)⟩

end Kirchhoff.Certificate.Physical
