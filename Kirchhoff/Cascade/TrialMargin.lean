module

public import Kirchhoff.Cascade.Schedule
public import Kirchhoff.Cascade.ShortArcs
public import Kirchhoff.Cascade.TrialSlots

@[expose] public section

/-!
# Uniform margin on the section of a trial arc

The ideal section has at most three active labels. A perturbation of the
stored active coordinates changes its velocity radicand by a dimension
independent constant times the trial radius. The Gaussian passive tail and
the fixed terminal offsets then preserve a positive velocity in the full
finite system, before any matching equations have been imposed.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Modal Gluing Set Filter
open scoped Topology

section Margin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β E d m : ℝ}

/-- Lipschitz constant for the sum of at most three squares near a section. -/
def squareFactor (E : ℝ) : ℝ := 3 * (2*(E+2)+1)

theorem squareFactor_pos (hE : 0 ≤ E) : 0 < squareFactor E := by
  unfold squareFactor
  positivity

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_squares_close (hE : 0 ≤ E) (hd : 0 ≤ d) (hd' : d ≤ 1)
    {S : Finset ι} (hc : S.card ≤ 3) (x y : ι → ℝ)
    (hx : ∑ i ∈ S, x i ^ 2 ≤ E + 1)
    (hy : ∀ i ∈ S, |y i - x i| ≤ d) :
    |(∑ i ∈ S, y i ^ 2) - ∑ i ∈ S, x i ^ 2| ≤ squareFactor E * d := by
  have hterm (i : ι) (hi : i ∈ S) : |y i ^ 2 - x i ^ 2| ≤ (2 * (E+2) + 1) * d := by
    have hx' := (Finset.single_le_sum (f := fun i => x i ^ 2)
      (fun i _ => sq_nonneg _) hi).trans hx
    have hxi : |x i| ≤ E + 2 := by
      nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i)]
    have hadd : |y i + x i| ≤ 2 * (E+2) + 1 := by
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hxi, abs_le.mp (hy i hi)]
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul hadd (hy i hi) (abs_nonneg _) (by positivity)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, squareFactor, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end Margin

variable {N J : ℕ} {w : ℕ → ℕ} {α κ β E m : ℝ}
    {D : Data N w Pair} {x : Table N w Pair}

/-- Reindex the passive part of a trial node without omitting any mode. -/
theorem passive_sum (s : Node N w) (f : Label → ℝ) :
    ∑ i ∈ (activeModes s)ᶜ, f i.val = ∑ i ∈ passiveLabels N (edge s), f i := by
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact mem_passiveLabels.mpr ⟨mem_allLabels.mp i.property,
      fun h => (Finset.mem_compl.mp hi) ((mem_activeModes s i).mpr h)⟩
  · intro i _ j _ h
    exact Subtype.ext h
  · intro i hi
    obtain ⟨hr, hp⟩ := mem_passiveLabels.mp hi
    exact ⟨mode i hr, Finset.mem_compl.mpr (fun h => hp ((mem_activeModes s _).mp h)), rfl⟩
  · intro i _
    rfl

theorem input_slot (β E : ℝ) (x : Table N w Pair) (s : Node N w)
    (i : Mode N) (hi : i ∉ activeModes s) :
    slot (inputState β E x s) i = x s i := by
  apply slot_restore
  rintro rfl
  exact hi (activeMark s).property

theorem Data.passive_pair (hx : x ∈ D.box) (β E : ℝ) (s : Node N w)
    (i : Mode N) (hi : i ∉ activeModes s) :
    ‖ShortArcs.pair (inputState β E x s) i‖ ≤ 2 * D.R i.val.1 := by
  have h : ‖slot (inputState β E x s) i‖ ≤ D.R i.val.1 := by
    rw [input_slot _ _ _ _ _ hi]
    exact D.passive hx s i (fun h => hi ((mem_activeModes s i).mpr h))
  have hr := (norm_nonneg _).trans h
  simp only [slot, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at h
  have hx' := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have hv' := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [sq_abs] at hx' hv'
  apply le_of_sq_le_sq _ (by positivity)
  rw [ShortArcs.pair_sq]
  nlinarith [sq_nonneg (D.R i.val.1)]

/-- The margin estimate needs no control of the omitted pair. -/
theorem ideal_margin_close {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℝ}
    (r : ι) (x y : Gluing.Chart ι) (hc : Fintype.card ι ≤ 3)
    (hE : 0 ≤ E) (hβ : 0 ≤ β) (hd : 0 ≤ d) (hd' : d ≤ 1) (hd₁ : squareFactor E * d ≤ 1)
    (hm : 0 ≤ Mark.margin β E 0 0 r x) (hy : ∀ i, i ≠ r → ‖y i - x i‖ ≤ d) :
    |Mark.margin β E 0 0 r y - Mark.margin β E 0 0 r x| ≤
      (β + E + 3) * (squareFactor E * d) := by
  let S := (Finset.univ : Finset ι).erase r
  let X := ∑ i ∈ S, (x i).1 ^ 2
  let V := ∑ i ∈ S, (x i).2 ^ 2
  let Y := ∑ i ∈ S, (y i).1 ^ 2
  let W := ∑ i ∈ S, (y i).2 ^ 2
  have hc' : S.card ≤ 3 := (Finset.card_le_univ _).trans hc
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change 0 ≤ E + 0 - V - β * (X - 0) - (X - 0)^2 / 2 at hm
  have hX' : X ≤ E + 1 := by linarith [mul_nonneg hβ hX, sq_nonneg (X - 1)]
  have hV' : V ≤ E + 1 := by linarith [mul_nonneg hβ hX, sq_nonneg X]
  have hcoord (i : ι) (hi : i ∈ S) : |(y i).1 - (x i).1| ≤ d ∧ |(y i).2 - (x i).2| ≤ d := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub, max_le_iff] using
      hy i (Finset.mem_erase.mp hi).1
  have hp : |Y - X| ≤ squareFactor E * d := sum_squares_close hE hd hd' hc'
    (fun i => (x i).1) (fun i => (y i).1) hX' (fun i hi => (hcoord i hi).1)
  have hv : |W - V| ≤ squareFactor E * d := sum_squares_close hE hd hd' hc'
    (fun i => (x i).2) (fun i => (y i).2) hV' (fun i hi => (hcoord i hi).2)
  have ht : |β + (Y + X)/2| ≤ β + E + 2 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hp]
  have he : Mark.margin β E 0 0 r y - Mark.margin β E 0 0 r x =
      -(W-V) - (β + (Y + X)/2) * (Y-X) := by
    change (E + 0 - W - β * (Y - 0) - (Y - 0)^2 / 2) -
      (E + 0 - V - β * (X - 0) - (X - 0)^2 / 2) = _
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul]
  exact (add_le_add hv (mul_le_mul ht hp (abs_nonneg _) (by positivity))).trans_eq (by ring)

section Reindex

variable {ι ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]

private theorem sum_erase_equiv (e : ι ≃ ν) (i : ι) (f : ν → ℝ) :
    ∑ j ∈ Finset.univ.erase (e i), f j = ∑ j ∈ Finset.univ.erase i, f (e j) := by
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (e i))
  have h' := Finset.sum_erase_add Finset.univ (fun j => f (e j)) (Finset.mem_univ i)
  exact add_right_cancel ((h.trans (Equiv.sum_comp e f).symm).trans h'.symm)

theorem margin_equiv (e : ι ≃ ν) (β E B G : ℝ) (i : ι) (y : Gluing.Chart ν) :
    Mark.margin β E B G (e i) y = Mark.margin β E B G i (fun j => y (e j)) := by
  simp only [Mark.margin, sum_erase_equiv e i]

theorem restore_equiv (e : ι ≃ ν) (β E B G : ℝ) (i : ι) (y : Gluing.Chart ν) :
    (fun j => (Mark.restore β E B G (e i) y).1 (e j),
      fun j => (Mark.restore β E B G (e i) y).2 (e j)) =
      Mark.restore β E B G i (fun j => y (e j)) := by
  simp only [Mark.restore, e.injective.eq_iff, margin_equiv]

end Reindex

/-- Smallness of the trial radius relative to the common positive
reference velocity. -/
structure MarginScale (β E m d : ℝ) : Prop where
  nonneg : 0 ≤ d
  unit : d ≤ 1
  mass : squareFactor E * d ≤ 1
  error : (β + E + 3) * (squareFactor E * d) ≤ m^2

theorem eventually_marginScale (hκ : 0 < κ) (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m) :
    ∀ᶠ J : ℕ in atTop, ∀ j, MarginScale β E m (Cascade.δ κ J j) := by
  have hs := squareFactor_pos hE
  have hc : 0 < β + E + 3 := by positivity
  have h₁ := Gaussian.delta_small hκ zero_lt_one
  have h₂ := Gaussian.delta_small hκ (show 0 < 1 / squareFactor E by positivity)
  have h₃ := Gaussian.delta_small hκ
    (show 0 < m^2 / ((β + E + 3) * squareFactor E) by positivity)
  filter_upwards [eventually_ge_atTop 1, h₁, h₂, h₃] with J hJ h₁ h₂ h₃ j
  have hd := (Gaussian.delta_pos κ J j).le
  have hd' : δ κ J j ≤ δ κ J j := le_rfl
  refine ⟨hd, hd'.trans (h₁ j), ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hs).mp (hd'.trans (h₂ j))
  · rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (mul_pos hc hs)).mp (hd'.trans (h₃ j))

theorem Data.active_dist (hx : x ∈ D.box) (s : Node N w)
    (hd : 0 ≤ D.δ (gen s)) (hα : 0 ≤ D.α)
    (i : ↥(activeModes s)) (hi : i ≠ activeMark s) :
    ‖x s i.val - D.ref s i.val‖ ≤ D.δ (gen s) := by
  have hne : i.val.val ≠ omitted s := fun he => hi (Subtype.ext (Subtype.ext he))
  refine (D.active hx s i.val ((mem_activeModes s _).mp i.property) hne).trans ?_
  rw [Data.scale]
  split
  · exact le_refl _
  · exact mul_le_of_le_one_right hd (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity)))

theorem Data.ideal_margin (hx : x ∈ D.box) (s : Node N w)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hα : 0 ≤ D.α)
    (hd : MarginScale β E m (D.δ (gen s)))
    (href : 2*m^2 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => D.ref s i.val)) :
    m^2 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => x s i.val) := by
  have hc : Fintype.card ↥(activeModes s) ≤ 3 := by
    rw [Fintype.card_coe]
    exact activeModes_card s
  have h := ideal_margin_close (activeMark s) (fun i => D.ref s i.val)
    (fun i => x s i.val) hc hE hβ hd.nonneg hd.unit hd.mass
    ((show 0 ≤ 2*m^2 by positivity).trans href) (Data.active_dist hx s hd.nonneg hα)
  linarith [(abs_le.mp h).1, hd.error]

/-- Convert the finite-system passive sum to the edge/step array used in
the telescoping estimate. This also holds at both copies of a middle. -/
theorem Data.component_passive (hx : x ∈ D.box) (P : Pair →L[ℝ] ℝ) (s : Node N w) :
    ∑ i ∈ (activeModes s)ᶜ, P (x s i) ^ 2 =
      Freeze.passive N (edge s) (Data.component P x (edge s) (index s)) := by
  rw [Freeze.passive, ← passive_sum s (fun i => Data.component P x (edge s) (index s) i ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [component, array, dite_eq_left (mem_allLabels.mp i.property)]
  change P (x s i) ^ 2 = P (descend x (stamp s) i) ^ 2
  rw [Data.descend_eq hx s]


/-- The required reference margin is the squared velocity on the ideal
section. No prescription for the marked entry of the table is needed. -/
theorem Data.reference_margin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Node N w) (o : ι) (e : ι ≃ ↥(activeModes s)) (he : e o = activeMark s)
    {z : Modal.State ι} (hE : Modal.energy β z = E) (hz : z.1 o = 0)
    (hslot : ∀ j, j ≠ o → slot z j = D.ref s (e j).val) :
    Mark.margin β E 0 0 (activeMark s) (fun i => D.ref s i.val) = z.2 o ^ 2 := by
  rw [← he, margin_equiv e]
  have h := section_energy (r := o) (y := fun j => D.ref s (e j).val) β E 0 0 hz hslot
  have h' := energy_shift β 0 z
  rw [sub_zero, hE] at h'
  unfold margin at h
  linarith

/-- Application to a profile indexed only by the non-omitted slots. -/
theorem Data.ideal_margin_of_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hx : x ∈ D.box) (s : Node N w)
    (o : ι) (i : {j : ι // j ≠ o}) (hc : Fintype.card {j : ι // j ≠ o} = slotCount (edge s))
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hα : 0 ≤ D.α) (hm : 0 < m)
    (hd : MarginScale β E m (D.δ (gen s))) {z : Modal.State ι}
    (hen : Modal.energy β z = E) (hz : z.1 o = 0) (hv : 2*m ≤ z.2 o)
    (hslot : ∀ j : {j : ι // j ≠ o}, slot z j.val = D.ref s (profileSlot s i hc j)) :
    m^2 ≤ Mark.margin β E 0 0 (activeMark s) (fun j => x s j.val) := by
  apply Data.ideal_margin hx s hβ hE hα hd
  have hs (j : ι) (hj : j ≠ o) : slot z j = D.ref s (profileEquiv s o i hc j).val :=
    (hslot ⟨j, hj⟩).trans (congrArg (D.ref s) (profileEquiv_kept s o i hc ⟨j, hj⟩).symm)
  rw [Data.reference_margin s o (profileEquiv s o i hc) (profileEquiv_omitted s o i hc) hen hz hs]
  nlinarith [sq_nonneg m]

end Kirchhoff.Cascade.Trial
