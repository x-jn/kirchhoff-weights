module

public import Kirchhoff.Cascade.TrialFlight
public import Kirchhoff.Cascade.Residual

@[expose] public section

/-!
# Coefficient jumps before imposing the matching equations

The linear correction gives a direct comparison between an independently
evolved outgoing active state and the corrected destination. The difference
is the derivative of the return applied to the change at the source. Both
ends of that change are in the same trial ball. At the destination the two
omitted positions vanish, and the passive terms are handled by freezing.
This estimate also applies to a target represented on two adjacent edges.
-/

noncomputable section

namespace Kirchhoff.Cascade.TrialArc

open Gluing Trial ActiveSlots Modal Set

variable {N J : ℕ} {w : ℕ → ℕ} {s t : Node N w} {L κ : ℝ}
  {D : Data N w Pair} {x y : Table N w Pair} {Y : State (Mode N)}

/-- The lifted return has the same operator bound as the retained return,
independently of how many other coordinates are present. -/
theorem norm_liftMap_fderiv_le {ι α γ : Type*} [Fintype ι] [Fintype α] [Fintype γ]
    (e : α ↪ ι) (e' : γ ↪ ι) {F : Chart α → Chart γ} {a : Chart α}
    (hF : DifferentiableAt ℝ F a) :
    ‖fderiv ℝ (liftMap e e' F) (pad e a)‖ ≤ ‖fderiv ℝ F a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro p
  rw [fderiv_liftMap_apply e e' hF, norm_pad]
  exact ((fderiv ℝ F a).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (extract_le e p) (norm_nonneg _))

/-- A correction on the active coordinates with a uniform bound on the
derivative at the reference input. -/
def BoundedCorrection (L : ℝ) (s t : Node N w) (x y : Table N w Pair)
    (Y : State (Mode N)) : Prop :=
  ∃ C : Correction (Mode N), ‖fderiv ℝ C.F C.a‖ ≤ L ∧ C.active = activeModes s ∧
    C.LinearStep (markMode s) (markMode t) (x s) Y ∧
    C.Fixed (markMode s) (markMode t) (y s) (y t)

section Profile

variable {ι : Type*} [Fintype ι] {F : Chart ι → Chart ι} {a : Chart ι}

theorem BoundedCorrection.of_profile (hst : Step s t) (i : ι)
    (hs : Fintype.card ι = slotCount (edge s))
    (ht : Fintype.card ι = slotCount (edge t))
    (hF : DifferentiableAt ℝ F a) (hL : ‖fderiv ℝ F a‖ ≤ L) {u v : Chart ι}
    (hlin : v - fderiv ℝ F a u = extract (profileSlot t i ht) (slot Y) - F a -
      fderiv ℝ F a (extract (profileSlot s i hs) (x s) - a))
    (hsrc : extract (profileSlot s i hs) (y s) = a + u)
    (hdst : extract (profileSlot t i ht) (y t) = F a + v) :
    BoundedCorrection L s t x y Y :=
  ⟨correction (profileSlot s i hs) (profileSlot t i ht) (activeModes s) F a u v,
    (norm_liftMap_fderiv_le _ _ hF).trans hL, rfl,
    (linear_iff _ _ (profileSlot_covers i hs) (hst.profile_covers i ht) hF).mpr hlin,
    (fixed_iff _ _ (profileSlot_covers i hs) (hst.profile_covers i ht)).mpr ⟨hsrc, hdst⟩⟩

open UniformInverse

theorem BoundedCorrection.of_weighted (hst : Step s t) (i : ι)
    (hs : Fintype.card ι = slotCount (edge s))
    (ht : Fintype.card ι = slotCount (edge t))
    (hF : DifferentiableAt ℝ F a) (hL : ‖fderiv ℝ F a‖ ≤ L)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : ℤ → Chart ι →L[ℝ] Chart ι) (P : ℤ → W ≃L[ℝ] Chart ι)
    {δ : ℝ} (hδ : 0 < δ) (k : ℤ) (hD : D k = fderiv ℝ F a)
    (u v : W)
    (hlin : v - conjugate D P k u = δ⁻¹ • (P (k+1)).symm
      (extract (profileSlot t i ht) (slot Y) - F a -
        D k (extract (profileSlot s i hs) (x s) - a)))
    (hsrc : extract (profileSlot s i hs) (y s) = a + δ • P k u)
    (hdst : extract (profileSlot t i ht) (y t) = F a + δ • P (k+1) v) :
    BoundedCorrection L s t x y Y := by
  refine of_profile hst i hs ht hF hL ?_ hsrc hdst
  rw [← hD]
  exact (unscale_iff D P hδ k u v _).mpr hlin

end Profile

theorem BoundedCorrection.correction (h : BoundedCorrection L s t x y Y) :
    ∃ C : Correction (Mode N), (∀ i, i ∈ C.active ↔ i.val ∈ activeAt (edge s)) ∧
    C.LinearStep (markMode s) (markMode t) (x s) Y ∧
    C.Fixed (markMode s) (markMode t) (y s) (y t) := by
  obtain ⟨C, _, hc, ha⟩ := h
  exact ⟨C, hc.symm ▸ mem_activeModes s, ha⟩

/-- The linear correction equation controls the actual error between
the arc and the corrected active destination, even off a fixed point. -/
theorem BoundedCorrection.output (h : BoundedCorrection L s t x y Y) :
    ‖Gluing.restrict (activeModes s) (markMode t) (slot Y) -
      Gluing.restrict (activeModes s) (markMode t) (y t)‖ ≤
    L * ‖Gluing.restrict (activeModes s) (markMode s) (x s) -
      Gluing.restrict (activeModes s) (markMode s) (y s)‖ := by
  obtain ⟨C, hL, hc, hlin, hsrc, hdst⟩ := h
  rw [← hc, hsrc, hdst]
  have he :
      Gluing.restrict C.active (markMode t) (slot Y) - (C.F C.a + C.w') =
      fderiv ℝ C.F C.a (Gluing.restrict C.active (markMode s) (x s) - (C.a + C.w)) := by
    rw [← sub_sub, ← sub_sub, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr hlin.symm
  rw [he]
  exact ((fderiv ℝ C.F C.a).le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

theorem corrected_le (hx : x ∈ D.box) (hy : ActiveBounds D y)
    (hα : 0 ≤ D.α) (hδ : D.δ = δ κ J) (s : Node N w) :
    ‖Gluing.restrict (activeModes s) (markMode s) (x s) -
      Gluing.restrict (activeModes s) (markMode s) (y s)‖ ≤ 2 * δ κ J (gen s) := by
  have hd (j) : 0 ≤ D.δ j := by rw [hδ]; exact (Gaussian.delta_pos ..).le
  rw [← hδ]
  have hr := hd (gen s)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply, Gluing.restrict]
  split
  · next h =>
    have ha := (mem_activeModes s i).mp h.1
    have ho : i.val ≠ omitted s := fun e => h.2 (Subtype.ext e)
    rw [two_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (D.ref s i) _).trans (add_le_add ?_ ?_)
    · exact (D.active hx s i ha ho).trans (Residual.scale_le hα hd s i)
    · rw [norm_sub_rev]
      exact (hy.error s i ha ho).trans (Residual.scale_le hα hd s i)
  · simp only [sub_self, norm_zero]
    positivity

theorem BoundedCorrection.positions (hc : BoundedCorrection L s t x y Y)
    (hx : x ∈ D.box) (hy : ActiveBounds D y) (hα : 0 ≤ D.α) (hδ : D.δ = δ κ J)
    (st : Step s t) (hzero : Y.1 (markMode t) = 0) (β E : ℝ) :
    ∀ i ∈ activeModes s,
      |Y.1 i - (inputState β E x t).1 i| ≤ (2 * L + 2) * δ κ J (gen s) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hc.choose_spec.1
  have hj : gen t = gen s := by rw [gen, gen, st.1]
  have hy' := corrected_le hx hy hα hδ t
  rw [← st.activeModes_eq, hj, norm_sub_rev] at hy'
  have ho := hc.output.trans (mul_le_mul_of_nonneg_left (corrected_le hx hy hα hδ s) hL)
  have hdiff : ‖Gluing.restrict (activeModes s) (markMode t) (slot Y) -
      Gluing.restrict (activeModes s) (markMode t) (x t)‖ ≤ (2 * L + 2) * δ κ J (gen s) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (Gluing.restrict (activeModes s) (markMode t) (y t)) _).trans ?_
    exact (add_le_add ho hy').trans (le_of_eq (by ring))
  intro i hi
  by_cases h : i = markMode t
  · subst i
    rw [hzero, inputState, restore_x, sub_zero, abs_zero]
    exact (norm_nonneg _).trans hdiff
  · have hp := (norm_fst_le _).trans ((norm_le_pi_norm _ i).trans hdiff)
    simpa [Gluing.restrict, hi, h, slot, inputState, restore, Mark.restore] using hp

/-- The comparison uses positions only. At a marked mode the omitted
velocity is irrelevant for the value of the coefficient. -/
theorem coeff_jump_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Finset ι}
    {z z' : State ι} {ε d V β B : ℝ} (hA : A.card ≤ 3)
    (hz : ‖z‖ ≤ V) (hz' : ‖z'‖ ≤ V) (hd : 0 ≤ d)
    (hp : ∀ i ∈ A, |z.1 i - z'.1 i| ≤ d)
    (hf : |(∑ i ∈ Aᶜ, z.1 i ^ 2) - B| ≤ ε)
    (hf' : |(∑ i ∈ Aᶜ, z'.1 i ^ 2) - B| ≤ ε) :
    |Modal.coeff (β - B) z - Modal.coeff (β - B) z'| ≤ 6 * V * d + (ε + ε) := by
  have hv : 0 ≤ V := (norm_nonneg _).trans hz
  rw [ShortArcs.restrict_coeff A β B z, ShortArcs.restrict_coeff A β B z', add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans (add_le_add hf hf')))
  unfold Modal.coeff ShortArcs.restrict
  simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : A, 2 * V * d := by
      apply Finset.sum_le_sum
      intro i _
      refine (Freeze.abs_sq_sub_bound ((ShortArcs.coords_le z i.val).1.trans hz)
        ((ShortArcs.coords_le z' i.val).1.trans hz')).trans ?_
      exact mul_le_mul_of_nonneg_left (hp i.val i.property) (by positivity)
    _ = A.card * (2 * V * d) := by simp
    _ ≤ 3 * (2 * V * d) := by gcongr; exact_mod_cast hA
    _ = _ := by ring

open ShortArcs (ceiling norm_energy_bound restored_energy_le)

variable {β E H m T ν ε d : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
  {η : ↥(activeModes s) → ℝ}

/-- Constant multiplying the single generation radius in the jump bound. -/
def jumpFactor (β E L : ℝ) := 2 + 6 * (ceiling β E + 2) * (2 * L + 2)

theorem jumpFactor_nonneg (β : ℝ) (hE : 0 ≤ E) (hL : 0 ≤ L) : 0 ≤ jumpFactor β E L := by
  unfold jumpFactor ceiling
  positivity

theorem Estimates.input_bound (he : Estimates β E H m T ν ε ω σ x s η) :
    ‖inputState β E x s‖ ≤ ceiling β E + 2 :=
  norm_energy_bound (sub_nonneg.mpr he.hb)
    (restored_energy_le he.hB he.hb he.hG he.positive.le)

theorem Estimates.flow_bound (he : Estimates β E H m T ν ε ω σ x s η) (d : ℝ) :
    ‖localArc β E ω σ x s d‖ ≤ ceiling β E + 2 := by
  refine norm_energy_bound (sub_nonneg.mpr he.hb) ?_
  rw [localArc, energy_flow]
  exact restored_energy_le he.hB he.hb he.hG he.positive.le

theorem Estimates.initial_freeze (he : Estimates β E H m T ν ε ω σ x s η) :
    |(∑ i ∈ (activeModes s)ᶜ, (inputState β E x s).1 i ^ 2) - B x| ≤ ε := by
  have heq : ∑ i ∈ (activeModes s)ᶜ, (inputState β E x s).1 i ^ 2 =
      ∑ i ∈ (activeModes s)ᶜ, (x s i).1 ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : i ≠ markMode s :=
      fun e => Finset.mem_compl.mp hi (e.symm ▸ (activeMark s).property)
    simp [inputState, restore, Mark.restore, h]
  rw [heq]
  exact he.hx

/-- A direct jump estimate on an unmatched step. The target table is the
one on the same edge. At a shared middle it agrees with the next edge
by the defining equalities of the trial box. -/
theorem BoundedCorrection.jump {η' : ↥(activeModes t) → ℝ}
    (hc : BoundedCorrection L s t x y (localArc β E ω σ x s d))
    (hx : x ∈ D.box) (hy : ActiveBounds D y) (hα : 0 ≤ D.α) (hκ : 0 ≤ κ)
    (hδ : D.δ = δ κ J) (st : Step s t)
    (he : Estimates β E H m T ν (δ κ J (gen s) ^ 2) ω σ x s η)
    (he' : Estimates β E H m T ν (δ κ J (gen t) ^ 2) ω σ x t η')
    (hd : d ∈ Icc 0 T) (hz : (localArc β E ω σ x s d).1 (markMode t) = 0) :
    |Modal.coeff (β - B x) (localArc β E ω σ x s d) -
      Modal.coeff (β - B x) (inputState β E x t)| ≤ jumpFactor β E L * δ κ J (gen s) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hc.choose_spec.1
  have hj : gen t = gen s := by rw [gen, gen, st.1]
  have hpass := he'.initial_freeze
  rw [← st.activeModes_eq, hj] at hpass
  have hpos := Gaussian.delta_pos κ J (gen s)
  refine (coeff_jump_aux he.hA (he.flow_bound d) he'.input_bound ?_
    (hc.positions hx hy hα hδ st hz β E) (he.hfreeze _ hd) hpass).trans ?_
  · positivity
  · unfold jumpFactor
    linarith only [mul_le_of_le_one_right hpos.le (Residual.delta_le_one (J := J) (j := gen s) hκ)]

end Kirchhoff.Cascade.TrialArc
