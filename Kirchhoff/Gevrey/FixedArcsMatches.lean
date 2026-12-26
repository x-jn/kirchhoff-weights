module

public import Kirchhoff.Gevrey.FixedArcsData

@[expose] public section

/-!
# From local correction equations to a fixed-energy matched table

No continuity of the choice of correction witnesses is required. The
transfer and its inverse only depend on the trial input and the arc time.
Adapted from Jianuo Xu, `Cascade/MatchedTable`, `Cascade/TrialContinuity`
and `Cascade/FarMatching`, 4b330a2d82b80b1d2d35148af923ff28271aed96
(CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.ArcTable

open Gluing Set

variable {N : ℕ} {w : ℕ → ℕ} {β E r a η l u : ℝ} {e : Label ↪ ℕ} {H : ℕ → ℝ}

theorem fixedInput_continuous (β E : ℝ) (s : Node N w) :
    Continuous (fun x => fixedInput β E x s) := by
  unfold fixedInput restore Modal.Mark.restore
  apply Continuous.prodMk <;> apply continuous_pi_iff.mpr <;> intro i
  · by_cases hi : i = markMode s <;> simp only [hi, ↓reduceIte] <;> fun_prop
  · by_cases hi : i = markMode s
    · simp only [hi, ↓reduceIte, Modal.Mark.margin]
      fun_prop
    · simp only [hi, ↓reduceIte]
      fun_prop

theorem fixedTransfer_det (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) (k : ℕ) (i : Mode N) :
    (fixedTransfer β E ω σ time x k i).toContinuousLinearMap.det = 1 := by
  by_cases hk : k < Trial.offset w (4*N)
  · obtain ⟨s,t,st,rfl⟩ := step_at (N := N) (w := w) hk
    rw [fixedTransfer_step β E ω σ time x st i]
    exact Gluing.det_transfer _ _ _ _ _
  · rw [fixedTransfer, outgoing, dite_eq_right hk]
    change LinearMap.det (1 : Pair →ₗ[ℝ] Pair) = 1
    exact map_one _

section Continuity

variable (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
  {U : Set (Table N w Pair)} {time : Table N w Pair → Node N w → ℝ}
  (ht : ∀ s t, Step s t → ContinuousOn (fun x => time x s) U)

include ht

theorem fixedTransfer_continuousOn (k : ℕ) (i : Mode N) :
    ContinuousOn (fun x => (fixedTransfer β E ω σ time x k i).toContinuousLinearMap) U := by
  by_cases hk : k < Trial.offset w (4 * N)
  · obtain ⟨s, t, h, rfl⟩ := step_at (w := w) (N := N) hk
    simp_rw [fixedTransfer_step β E ω σ time _ h i]
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_transfer (b := fun _ : U => β) (ρ := fun _ : U => rates ω σ s)
      (z := fun x : U => fixedInput β E x.val s) (T := fun x : U => time x.val s) i
      continuous_const continuous_const ((fixedInput_continuous β E s).comp continuous_subtypeVal)
      (continuousOn_iff_continuous_domRestrict.mp (ht s t h))
  · simp only [fixedTransfer, outgoing, dite_eq_right hk]
    exact continuousOn_const

theorem fixedTransfer_symm_continuousOn (k : ℕ) (i : Mode N) :
    ContinuousOn (fun x => (fixedTransfer β E ω σ time x k i).symm.toContinuousLinearMap) U := by
  simp_rw [← ContinuousLinearMap.inverse_equiv]
  intro x hx
  exact (contDiffAt_map_inverse (n := 1) (fixedTransfer β E ω σ time x k i)).continuousAt
    |>.comp_continuousWithinAt
      (f := fun y => (fixedTransfer β E ω σ time y k i).toContinuousLinearMap)
      (fixedTransfer_continuousOn β E ω σ ht k i x hx)

end Continuity

/-- Conditions supplied by the first-return and correction estimates at
a single node. Both offsets in the restore map are exactly zero. -/
structure FixedStepControl (β E l u : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x y : Table N w Pair) (s t : Node N w) (τ : ℝ) : Prop where
  duration : τ ∈ Icc l u
  positive : 0 < margin β E 0 0 (markMode s) (x s)
  crossing : (fixedArc β E ω σ x s τ).1 (markMode t) = 0 ∧
    0 < (fixedArc β E ω σ x s τ).2 (markMode t)
  correction : ∃ A : Correction (Mode N),
    (∀ i : Mode N, i ∈ A.active ↔ i.val ∈ activeAt (edge s)) ∧
    A.LinearStep (markMode s) (markMode t) (x s) (fixedArc β E ω σ x s τ) ∧
    A.Fixed (markMode s) (markMode t) (y s) (y t)

variable {D : Data N w Pair} {time : Table N w Pair → Node N w → ℝ}
  {c : Table N w Pair → Table N w Pair} {x : Table N w Pair}

theorem exists_fixed_fits (hN : 0 < N) (hx : x ∈ D.box) (hr : D.R = fixedRadius η H)
    (hm : Matches c (fixedTransfer β E (fun i => freq (e i.val)) (fun j => r * a^j) time) x)
    (hc : ∀ s t, Step s t → FixedStepControl β E l u (fun i => freq (e i.val))
      (fun j => r * a^j) x (c x) s t (time x s)) :
    ∃ A : ArcTable N w, A.FixedFits e r a η H l u β E := by
  have hs (s : Node N w) : ∃ B : Correction (Mode N), ∀ t, Step s t →
      Matched β (rates (fun i => freq (e i.val)) (fun j => r * a^j) s)
        (fixedInput β E x s) (time x s) (markMode s) (markMode t) (x s) (x t) B := by
    by_cases h : ∃ t, Step s t
    · obtain ⟨t, ht⟩ := h
      obtain ⟨B, ha, hlin, hfix⟩ := (hc s t ht).correction
      refine ⟨B, fun t' ht' => ?_⟩
      obtain rfl := (step_unique ht ht' rfl).2
      exact matched_of_fixedTransfer hm ht ha (hc _ _ ht).crossing hlin hfix
    · exact ⟨⟨∅, 0, 0, 0, 0⟩, fun t ht => (h ⟨t, ht⟩).elim⟩
  choose B hB using hs
  refine ⟨⟨D, x, time x, B⟩, FixedFits.of_steps hx hr (fun s t h => (hc s t h).duration) ?_ hB⟩
  have hk : 0 < Trial.offset w (4*N) := by
    simpa using offset_strictMono w (show 0 < 4*N by omega)
  obtain ⟨s, t, hs, he⟩ := step_at (w := w) (N := N) hk
  change 0 < margin β E 0 0 (markedAt N w 0) (descend x 0)
  rw [← he, markedAt_stamp, Data.descend_eq hx]
  exact (hc s t hs).positive

#print axioms fixedTransfer_det
#print axioms fixedTransfer_continuousOn
#print axioms fixedTransfer_symm_continuousOn
#print axioms exists_fixed_fits

end Kirchhoff.Cascade.Trial.ArcTable
