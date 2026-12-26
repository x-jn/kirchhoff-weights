module

public import Kirchhoff.Gevrey.ClippingComparison
public import Kirchhoff.Cascade.TrialBand
public import Kirchhoff.Cascade.PassiveBridge

@[expose] public section

/-!
# The clipped boundary row and chronological propagation

The trial matrix is the unmodified physical transfer in both orientations.
The formula `propagate` starts at the switch from a predicted pair only
when moving toward the outer endpoint. At the switch itself it retains
the corrected pair. On the band this is exactly the bounded interpolation
`fill`, and past the outer endpoint it continues by the old action `move`.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Products
open Trial (Transfer inward spanLength normal bandProduct move)
open scoped RealInnerProductSpace InnerProduct Topology

variable {A B : ℕ → Transfer} {g d : ℕ → ℝ} {o t r : ℕ}
  {b K ε η : ℝ} {e : Plane} {v u : Pair}

def bandBlock (A : ℕ → Transfer) (g : ℕ → ℝ) (o t : ℕ) : Op :=
  block (inward A o t) g (spanLength o t)

def row (b : ℝ) (A : ℕ → Transfer) (g : ℕ → ℝ) (o t : ℕ) (e : Plane) : Pair →L[ℝ] ℝ :=
  normal (shear b (bandBlock A g o t) e) e

def forecast (b : ℝ) (P : Op) (e : Plane) (v : Pair) : Pair :=
  asPair (⟪e, asPair.symm v⟫ • P (z b P e))

/-- The passive side of the switch, excluding the switch itself. -/
def away (o t r : ℕ) : Prop := (o < t ∧ r < t) ∨ (t < o ∧ t < r)

instance (o t r : ℕ) : Decidable (away o t r) := by unfold away; infer_instance

/-- The only chronological step on which correction can be necessary. -/
def adjacent (o t r : ℕ) : Prop := (o < t ∧ r+1 = t) ∨ (t < o ∧ r = t)

def propagate (b : ℝ) (A : ℕ → Transfer) (g : ℕ → ℝ) (o t : ℕ) (e : Plane)
    (v : Pair) (r : ℕ) : Pair :=
  move A t r (if away o t r then forecast b (bandBlock A g o t) e v else v)

/-- Number of inward steps from the outer stamp to `r` in the band. -/
def coord (o t r : ℕ) : ℕ := if o ≤ t then r-o else o-r

theorem coord_le (hr : r ∈ Set.uIcc t o) : coord o t r ≤ spanLength o t := by
  rw [Set.mem_uIcc] at hr
  unfold coord spanLength
  split <;> omega

theorem coord_end (o t : ℕ) : coord o t t = spanLength o t := by
  unfold coord spanLength
  split <;> omega

theorem coord_lt (hr : r ∈ Set.uIcc t o) (hne : r ≠ t) : coord o t r < spanLength o t := by
  rw [Set.mem_uIcc] at hr
  unfold coord spanLength
  split <;> omega

theorem row_le (he : ‖e‖ = 1) (b : ℝ) (A : ℕ → Transfer) (g : ℕ → ℝ)
    (o t : ℕ) (v : Pair) : ‖row b A g o t e v‖ ≤ ‖v‖ :=
  Trial.normal_le (shear_det he _ _) he v

theorem row_zero (he : ‖e‖ = 1) (b : ℝ) (A : ℕ → Transfer) (g : ℕ → ℝ)
    (o t : ℕ) (v : Pair) :
    row b A g o t e v = 0 ↔ asPair.symm v ∈ line (shear b (bandBlock A g o t) e) e :=
  Trial.normal_zero (shear_det he _ _) he v

theorem row_exact (hb : 0 < b) (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ g j)
    (hl : b ≤ ‖((bandBlock A g o t)†) e‖) :
    row b A g o t e = normal (bandProduct A o t) e := by
  unfold bandBlock at hl
  rw [row, bandBlock, normal, band_perp_exact hb he hg hl]
  rfl

theorem row_defect (hb : 0 < b) (he : ‖e‖ = 1)
    (A : ℕ → Transfer) (g : ℕ → ℝ) (o t : ℕ) :
    ‖row b A g o t e - normal 1 e‖ ≤ 2 * (‖defect (bandBlock A g o t) e‖ / b) := by
  have h := Trial.normal_close (shear_det he b (bandBlock A g o t)) he
  rw [shear_axis he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (heading_bound hb _ _) (by norm_num))

theorem row_empty (hb : 0 < b) (hb' : b ≤ 1) (he : ‖e‖ = 1)
    (A : ℕ → Transfer) (g : ℕ → ℝ) (t : ℕ) :
    row b A g t t e = normal 1 e := by
  have hs : shear b 1 e = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [shear_apply, empty_heading hb hb' he, sub_self, smul_zero, add_zero]
    rfl
  simp [row, bandBlock, spanLength, hs]

/-- An empty band is free, and every nonempty band uses only its defect
upper bound. The normalized product itself may be arbitrarily small. -/
theorem row_bound (hb : 0 < b) (hb' : b ≤ 1) (he : ‖e‖ = 1) (hε : 0 ≤ ε)
    (h : spanLength o t ≠ 0 → ‖defect (bandBlock A g o t) e‖ ≤ ε) :
    ‖row b A g o t e - normal 1 e‖ ≤ 2 * (ε / b) := by
  by_cases hne : spanLength o t ≠ 0
  · exact (row_defect hb he _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h hne) hb.le) (by norm_num))
  have hs : o = t := by unfold spanLength at hne; omega
  rw [hs, row_empty hb hb' he, sub_self, norm_zero]
  positivity

theorem forecast_residual (hb : 0 < b) (he : ‖e‖ = 1) {P : Op}
    (hv : asPair.symm v ∈ line (shear b P e) e) :
    ‖v - forecast b P e v‖ ≤ 2 * ‖v‖ := by
  have h := (mem_line he _ _ _).mp hv
  have h' : ‖asPair.symm v - ⟪e, asPair.symm v⟫ • P (z b P e)‖ ≤ ‖asPair.symm v‖ := by
    conv_lhs =>
      arg 1
      lhs
      rw [h]
    rw [← smul_sub, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (heading_residual hb he P)).trans
      (projection_bound he _)
  have ha := asPair_bound (asPair.symm v - ⟪e, asPair.symm v⟫ • P (z b P e))
  rw [map_sub, ContinuousLinearEquiv.apply_symm_apply] at ha
  exact ha.trans (h'.trans (asPair_symm_bound _))

theorem forecast_exact (hb : 0 < b) (he : ‖e‖ = 1) {P : Op}
    (hl : b ≤ ‖(P†) e‖) (hv : asPair.symm v ∈ line (shear b P e) e) :
    forecast b P e v = v := by
  have h := (mem_line he _ _ _).mp hv
  rw [heading_exact hb hl, axis] at h
  rw [forecast, z_exact hb hl, ← h, ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem propagate_self (b : ℝ) (A : ℕ → Transfer) (g : ℕ → ℝ) (o t : ℕ)
    (e : Plane) (v : Pair) : propagate b A g o t e v t = v := by
  simp [propagate, away]

@[simp] theorem propagate_empty (b : ℝ) (A : ℕ → Transfer) (g : ℕ → ℝ) (t : ℕ)
    (e : Plane) (v : Pair) (r : ℕ) : propagate b A g t t e v r = move A t r v := by
  simp [propagate, away]

theorem propagate_exact (hb : 0 < b) (he : ‖e‖ = 1)
    (hl : b ≤ ‖((bandBlock A g o t)†) e‖) (hv : row b A g o t e v = 0) (r : ℕ) :
    propagate b A g o t e v r = move A t r v := by
  have h := (row_zero he _ _ _ _ _ _).mp hv
  rw [propagate, forecast_exact hb he hl h, ite_self]

theorem propagate_step (hn : ¬adjacent o t r) (b : ℝ) (A : ℕ → Transfer) (g : ℕ → ℝ)
    (e : Plane) (v : Pair) :
    A r (propagate b A g o t e v r) = propagate b A g o t e v (r+1) := by
  have h : away o t r ↔ away o t (r+1) := by unfold adjacent at hn; unfold away; omega
  rw [propagate, propagate, if_congr h rfl rfl, Trial.move_succ]

theorem propagate_step_exact (hb : 0 < b) (he : ‖e‖ = 1)
    (hl : b ≤ ‖((bandBlock A g o t)†) e‖) (hv : row b A g o t e v = 0) (r : ℕ) :
    A r (propagate b A g o t e v r) = propagate b A g o t e v (r+1) := by
  rw [propagate_exact hb he hl hv, propagate_exact hb he hl hv, Trial.move_succ]

theorem propagate_residual (hb : 0 < b) (he : ‖e‖ = 1) (hv : row b A g o t e v = 0)
    (r : ℕ) :
    ‖A r (propagate b A g o t e v r) - propagate b A g o t e v (r+1)‖ ≤
      max 1 ‖(A r).toContinuousLinearMap‖ * (2 * ‖v‖) := by
  have hf := forecast_residual hb he ((row_zero he _ _ _ _ _ _).mp hv)
  by_cases h : adjacent o t r
  · rcases h with ⟨ho, rfl⟩ | ⟨ho, rfl⟩
    · have ha : away o (r+1) r := Or.inl ⟨ho, Nat.lt_succ_self _⟩
      rw [propagate_self, propagate, ite_eq_left ha, ← Trial.move_succ, Trial.move_self,
        norm_sub_rev]
      exact hf.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · have ha : away o r (r+1) := Or.inr ⟨ho, Nat.lt_succ_self _⟩
      rw [propagate_self, propagate, ite_eq_left ha, Trial.move_succ, Trial.move_self, ← map_sub]
      exact ((A r).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul (le_max_right _ _) hf (norm_nonneg _) (by positivity))
  · rw [propagate_step h, sub_self, norm_zero]
    positivity

theorem propagate_far (hr : o ∈ Set.uIcc t r) (b : ℝ) (A : ℕ → Transfer)
    (g : ℕ → ℝ) (e : Plane) (v : Pair) :
    propagate b A g o t e v r = move A o r (propagate b A g o t e v o) := by
  rw [Set.mem_uIcc] at hr
  have h : away o t r ↔ away o t o := by unfold away; omega
  rw [propagate, propagate, Trial.move_cancel, if_congr h rfl rfl]

/-- Version of the chronological identification retaining the exact node
coordinate, including in the future-facing band. -/
theorem move_coord (hd : ∀ j, (A j).toContinuousLinearMap.det = 1)
    (v : Pair) (hr : r ∈ Set.uIcc t o) :
    asPair.symm (move A t r v) =
      Directions.extend (inward A o t) (spanLength o t) (asPair.symm v) (coord o t r) := by
  rw [Set.mem_uIcc] at hr
  by_cases ho : o ≤ t
  · rw [inward, ite_eq_left ho, spanLength, max_eq_right ho, min_eq_left ho,
      coord, ite_eq_left ho]
    let w := fun i => asPair.symm (move A t (o+i) v)
    have hw : ∀ i < t-o, Trial.factors A o i (w i) = w (i+1) := by
      intro i _
      rw [Trial.factors, ofPairOp_apply]
      dsimp only [w]
      rw [ContinuousLinearEquiv.apply_symm_apply, Nat.add_succ, Trial.move_succ]
      rfl
    have hx : w (t-o) = asPair.symm v := by
      dsimp only [w]
      rw [Nat.add_sub_of_le ho, Trial.move_self]
    rw [← extend_unique (Trial.factors_det hd o) hw hx (show r-o ≤ t-o by omega)]
    simp only [w, Nat.add_sub_of_le (show o ≤ r by omega)]
  · have hto := (not_le.mp ho).le
    rw [inward, ite_eq_right ho, spanLength, max_eq_left hto, min_eq_right hto,
      coord, ite_eq_right ho, show o-r = o-t-(r-t) by omega]
    rw [extend_reversed _ (show r-t ≤ o-t by omega), ← Trial.factors_move,
      Nat.add_sub_of_le (show t ≤ r by omega)]

/-- Exact identification with the bounded formula on every physical band
stamp. The endpoint does not have to satisfy the boundary equation. -/
theorem propagate_band (hd : ∀ j, (A j).toContinuousLinearMap.det = 1)
    (hg : ∀ j, 1 ≤ g j) (hr : r ∈ Set.uIcc t o) (b : ℝ) (e : Plane) (v : Pair) :
    asPair.symm (propagate b A g o t e v r) =
      fill b (inward A o t) g (spanLength o t) e (asPair.symm v) (coord o t r) := by
  by_cases h : r = t
  · subst r
    rw [propagate_self, coord_end, fill_end]
  have ha : away o t r := by rw [Set.mem_uIcc] at hr; unfold away; omega
  have hx : path b (inward A o t) g (spanLength o t) e (asPair.symm v) (spanLength o t) =
      asPair.symm (forecast b (bandBlock A g o t) e v) := by
    rw [forecast, ContinuousLinearEquiv.symm_apply_apply, path_end hg]
    rfl
  rw [propagate, ite_eq_left ha, move_coord hd _ hr, fill_of_lt (coord_lt hr h)]
  exact (extend_unique (z := path b (inward A o t) g (spanLength o t) e (asPair.symm v))
    (Trial.inward_det hd o t) (fun _ _ => path_step hg _ _ _ _ _ _) hx (coord_le hr)).symm

theorem propagate_bound (hb : 0 < b) (hbK : b ≤ K) (he : ‖e‖ = 1)
    (hd : ∀ j, (A j).toContinuousLinearMap.det = 1) (hg : ∀ j, 1 ≤ g j)
    (hk : ∀ k ≤ spanLength o t, ‖block (inward A o t) g k‖ ≤ K)
    (hr : r ∈ Set.uIcc t o) (v : Pair) :
    ‖propagate b A g o t e v r‖ ≤ 2 * (K/b) * ‖v‖ := by
  have h := asPair_bound (asPair.symm (propagate b A g o t e v r))
  rw [ContinuousLinearEquiv.apply_symm_apply, propagate_band hd hg hr] at h
  have hK := hb.trans_le hbK
  exact h.trans ((fill_bound hb hbK he hg (coord_le hr) (hk _ (coord_le hr)) _).trans
    ((mul_le_mul_of_nonneg_left (asPair_symm_bound v) (by positivity : 0 ≤ K/b)).trans_eq
      (by ring)))

/-- When a slow-increment constraint applies on the one exceptional step,
it is enough to use the two endpoint sizes. -/
theorem propagate_adjacent (hb : 0 < b) (hbK : b ≤ K) (he : ‖e‖ = 1)
    (hd : ∀ j, (A j).toContinuousLinearMap.det = 1) (hg : ∀ j, 1 ≤ g j)
    (hk : ∀ k ≤ spanLength o t, ‖block (inward A o t) g k‖ ≤ K)
    (ha : adjacent o t r) (v : Pair) :
    ‖propagate b A g o t e v (r+1) - propagate b A g o t e v r‖ ≤
      (1 + 2 * (K/b)) * ‖v‖ := by
  unfold adjacent at ha
  have hi : r ∈ Set.uIcc t o := by rw [Set.mem_uIcc]; omega
  have hj : r+1 ∈ Set.uIcc t o := by rw [Set.mem_uIcc]; omega
  rw [add_mul, one_mul]
  refine (norm_sub_le _ _).trans ?_
  rcases ha with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, propagate_self]
    exact add_le_add le_rfl (propagate_bound hb hbK he hd hg hk hi v)
  · subst r
    rw [propagate_self, add_comm ‖v‖]
    exact add_le_add (propagate_bound hb hbK he hd hg hk hj v) le_rfl

end Kirchhoff.Cascade.Clipping
