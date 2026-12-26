module

public import Kirchhoff.Cascade.TrialBandCells
public import Kirchhoff.Cascade.FarSections
public import Kirchhoff.Cascade.BandPhysical
public import Kirchhoff.Cascade.TrialReference

@[expose] public section

set_option linter.concreteInstances false

/-!
# Comparing actual and reference passive matrices at a stopping section

On a passive band the ideal and rounded frequencies belong to a common
compact interval. Its upper endpoint can depend on the band width. The
rounding error is quadratic in the scale of the trial coordinates.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Filter Set Directions Frequencies BandTransport

variable {N S K J : ℕ} {w : ℕ → ℕ} {β E a κ L U : ℝ} {Ω : Label → ℝ}
  {p : HalfStay.Route} {s t : Node N w} {x : Table N w Pair}

/-- The rounded frequency in the normalized variables of the step. -/
theorem rates_eq_rounded (h : Admissible S Ω) (a : ℝ) (s : Node N w) (i : Mode N) :
    rates (fun i => freq (h.embedding i.val)) (fun j => S * a^j) s i =
      ρ S Ω a (gen s) i.val := by
  rw [rates, h.freq_embedding]
  rfl

/-- Both rates satisfy the same band-dependent cap. -/
theorem passive_rates (h : Admissible S Ω) (ha : 1 ≤ a) (hL : 0 < L) (hU : 0 < U)
    (hΩ : ∀ i : Label, L * a^i.1 ≤ Ω i ∧ Ω i ≤ U * a^i.1)
    {i : Mode N} (hi : edge s ∈ bands K i.val) :
    |rates (fun i => freq (h.embedding i.val)) (fun j => S * a^j) s i| ≤ 3 * U / 2 * a^K ∧
      |Ω i.val / a ^ gen s| ≤ 3 * U / 2 * a^K := by
  have hp := zero_lt_one.trans_le ha
  have hn := ((mem_bands_iff ..).mp hi).1
  obtain ⟨hl, hu⟩ := hΩ i.val
  have hΩp : 0 < Ω i.val := lt_of_lt_of_le (by positivity) hl
  rw [rates_eq_rounded, abs_of_pos (h.rho_pos hp _ _), abs_of_pos (by positivity)]
  refine ⟨(h.near_bound ha hL hU hl hu hn.2 hn.1).2, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_assoc, ← pow_add, add_comm K]
  exact hu.trans (mul_le_mul (by linarith) (pow_le_pow_right₀ ha hn.1)
    (by positivity) (by positivity))

theorem ideal_active_lower (ha : 1 ≤ a) (hL : 0 < L)
    (hΩ : ∀ i : Label, L * a^i.1 ≤ Ω i) (s : Node N w) (i : ↥(activeModes s)) :
    L / 2 ≤ Far.idealRates Ω a s i := by
  have hp := zero_lt_one.trans_le ha
  have hi := mem_active_generation ((mem_activeModes s i.val).mp i.property)
  have hh : gen s ≤ i.val.val.1 := by unfold gen; omega
  apply (le_div_iff₀ (pow_pos hp _)).mpr
  exact (mul_le_mul (half_le_self hL.le) (pow_le_pow_right₀ ha hh)
    (pow_nonneg hp.le _) hL.le).trans (hΩ _)

/-- Express the actual transfer in the same norm as the reference cell. -/
theorem cell_transfer (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) (hst : Step s t) (i : Mode N) :
    (trialTransfer β E ω σ time x (stamp s) i).toContinuousLinearMap =
      Modal.passiveTransfer (β - TrialArc.B x) (rates ω σ s) (inputState β E x s)
        (rates ω σ s i) (time x s) := by
  rw [trialTransfer_step β E ω σ time x hst i]
  exact Gluing.pushCLM_eq_passiveTransfer _ _ _ _ _

end Kirchhoff.Cascade.Trial

namespace Kirchhoff.Cascade.Far

open Filter Set Frequencies Trial BandTransport
open Directions (ofPairOp ofPairOp_bound)
open Gluing (Pair)

variable {N S K J : ℕ} {w : ℕ → ℕ} {β E a α κ L U l u m v r : ℝ}
  {Ω : Label → ℝ} {p : HalfStay.Route} {d : Data N w Pair}
  {τ : Table N w Pair → Node N w → ℝ} {t₀ : Node N w → ℝ}

/-- A common transverse section about the trial and reference crossings.
The reference is allowed to lie outside the trial box. -/
structure Bracket (β E a u v r : ℝ) (Ω : Label → ℝ) (d : Data N w Pair)
    (τ : Table N w Pair → Node N w → ℝ) (t₀ : Node N w → ℝ) : Prop where
  zero : ∀ s t, ∀ st : Step s t,
    (TrialArc.ideal β E d.ref s (idealRates Ω a s) (t₀ s)).1 st.targetMark = 0
  window : ∀ x ∈ d.box, ∀ s t, ∀ st : Step s t, ∀ q ∈ Ioo (τ x s - r) (τ x s + r),
    ∃ lo hi, Icc lo hi ⊆ Icc 0 u ∧ q ∈ Icc lo hi ∧ t₀ s ∈ Icc lo hi ∧
      ∀ z ∈ Icc lo hi, v ≤ (TrialArc.ideal β E d.ref s (idealRates Ω a s) z).2 st.targetMark

/-- The cells used in the ideal band comparison are precisely the passive
propagators induced by the active reference at its actual return times. -/
def CellMatch (β E a : ℝ) (K : ℕ) (p : HalfStay.Route) (Ω : Label → ℝ)
    (d : Data N w Pair) (t₀ : Node N w → ℝ) : Prop :=
  ∀ s t, Step s t → ∀ i : Mode N, edge s ∈ bands K i.val →
    cell p w i.val (edge s) (index s) =
      ofPairOp (Modal.passiveTransfer β (idealRates Ω a s)
        (Modal.Mark.restore β E 0 0 (activeMark s) (fun k => d.ref s k.val))
        (Ω i.val / a ^ gen s) (t₀ s))

/-- Uniform cost per elementary comparison in a band of width K. -/
def cellFactor (β E a L U u m v : ℝ) (K : ℕ) : ℝ :=
  2 * TrialArc.transferFactor β E (activeMax a U) m u (L/2) v (3*U/2*a^K)

theorem cellFactor_nonneg (hβ : 0 ≤ β) (hE : 0 ≤ E) (ha : 0 ≤ a)
    (hU : 0 ≤ U) (hu : 0 ≤ u) : 0 ≤ cellFactor β E a L U u m v K :=
  mul_nonneg (by norm_num) (TrialArc.transferFactor_nonneg hβ hE (by positivity) hu)

/-- The comparison uses the induced duration of the actual flight. Its
matrix can depend on every coordinate of the trial table. -/
theorem cellComparison [Kirchhoff.Cascade.Growth] (h : Admissible S Ω) (ha : 1 ≤ a) (hα : 0 ≤ α)
    (hκ : 0 < κ) (hk : κ = Real.log a / 3) (hL : 0 < L) (hU : 0 < U) (hv : 0 < v)
    (hΩ : ∀ i : Label, L * a^i.1 ≤ Ω i ∧ Ω i ≤ U * a^i.1)
    (hS : Real.exp (4*κ*J) ≤ S) (hscale : ∀ j, MarginScale β E m (δ κ J j))
    (hc : Calibration β E a α κ U u S J Ω d) (hr : Reference β E a l u m v r Ω d τ)
    (hbr : Bracket β E a u v r Ω d τ t₀) (hmatch : CellMatch β E a K p Ω d t₀) :
    CellComparison β E a κ L U l u m v r (cellFactor β E a L U u m v K) K J p Ω
      (fun i => freq (h.embedding i.val)) (fun j => S*a^j) d τ := by
  intro he time hf x hx s t st i hi
  have hf₁ := hf x hx s t st
  obtain ⟨lo, hi', hwin, ht, ht₀, hvel⟩ := hbr.window x hx s t st _ hf₁.window
  obtain ⟨h₁,h₂⟩ := passive_rates h ha hL hU hΩ hi
  have hη := ideal_active_lower ha hL (fun i => (hΩ i).1) s st.targetMark
  have ha' := zero_lt_one.trans_le ha
  have hρ : |rates (fun i => freq (h.embedding i.val)) (fun j => S*a^j) s i -
      Ω i.val / a ^ gen s| ≤ δ κ J (gen s)^2 := by
    rw [rates_eq_rounded]
    refine (h.scaled_delta ha' hκ hk hS _ _).trans (mul_le_of_le_one_left (sq_nonneg _) ?_)
    have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ 2*κ*J))
    linarith
  have hh := (he x hx s).estimates.reference_transfer hx (hα.trans hc.alpha.ge)
    (congrFun hc.delta _) (hscale _) ((show 0 ≤ 2*m^2 by positivity).trans (hr.margin s))
    st.targetMark hwin ht ht₀ hf₁.zero (hbr.zero s t st) hv hη hvel h₁ h₂ hρ
  rw [cell_transfer _ _ _ _ _ _ st, hmatch s t st i hi, ← map_sub, cellFactor, mul_assoc]
  exact (ofPairOp_bound _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

/-- The ideal companion is obtained without an approximation by splitting
each connecting trajectory at the prescribed sections. -/
theorem cellMatch {P : ℕ} [NeZero P] {f g : ℝ} {b : Factors.Values P}
    {A : ℕ → PassiveRoute.Piece} (hc : ∀ n, Continuous (A n).c)
    (ht : ∀ s t, Step s t → clockAt A t = clockAt A s + t₀ s)
    (hp : ∀ s t, Step s t → ∀ z ∈ Set.uIcc 0 (t₀ s),
      (A (edge s)).c (clockAt A s + z) =
        Modal.coeff β (TrialArc.ideal β E d.ref s (idealRates (Factors.Ω a f g b) a s) z)) :
    CellMatch β E a K (PassiveRoute.route a f g b A) (Factors.Ω a f g b) d t₀ := by
  intro s t st i _
  rw [div_eq_inv_mul]
  exact cell_ideal (D := d) (a := a) (f := f) (g := g) (b := b)
    st (hc _) (ht s t st) (hp s t st) i.val

end Kirchhoff.Cascade.Far
