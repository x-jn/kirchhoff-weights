module

public import Kirchhoff.Gevrey.ActiveInverse

@[expose] public section

/-!
# A physical estimate for an inexact finite trajectory

All rows, including the two global endpoints, may have errors. This
permits an artificial end on a truncated comparison interval. The same
constants apply to arbitrary lengths and arbitrary projected lines
satisfying the common transversality margin.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ActiveInverse

open Cascade Cascade.UniformInverse Cascade.Wiring Filter
open scoped Classical

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {N : ℕ} {w : ℕ → ℕ} {kind : Edge N → K}
    {I : ∀ k, S k} {L R : Frames S} {μ η B H : ℝ}
    {A : ∀ k, ℤ → Operator (S k)} {p : Forms kind S} {u : Table w kind S}

/-- The five groups of defects are measured in the original coordinates,
with the scalar interior-end rows read in the fixed endpoint frames. -/
structure Defects (I : ∀ k, S k) (L R : Frames S)
    (A : ∀ k, ℤ → Operator (S k)) (p : Forms kind S) (u : Table w kind S) (B : ℝ) :
    Prop where
  recurrence : ∀ (e : Edge N) (i j : Times w e), j.val = i.val + 1 →
    ‖u e j - A (kind e) i.val (u e i)‖ ≤ B
  joins : ∀ e f : Edge N, f.val = e.val + 1 →
    ‖u e (last _ _) (I (kind e)) - u f (first _ _) (I (kind f))‖ ≤ B
  lines : ∀ (e : Edge N) (j : S (kind e)), j ≠ I (kind e) →
    |(p e j).1 (u e (last _ _) j)| ≤ B ∧ |(p e j).2 (u e (first _ _) j)| ≤ B
  initial : ∀ e : Edge N, e.val = 0 →
    |((L (kind e) (I (kind e))).symm (u e (first _ _) (I (kind e)))).2| ≤ B
  final : ∀ e : Edge N, e.val+1 = 4*N →
    |((R (kind e) (I (kind e))).symm (u e (last _ _) (I (kind e)))).1| ≤ B

/-- A zero weight leaves the two endpoint eigenframes unchanged. -/
theorem encode_first (I : ∀ k, S k) (L R : Frames S) (u : Table w kind S)
    (e : Edge N) (j : S (kind e)) :
    encode I L R 0 0 0 u e (first _ _) j =
      (L (kind e) j).symm (u e (first _ _) j) := by
  rw [encode_apply, width_zero, inv_one, one_smul, localFrame, ite_eq_left]
  change -(w e.val:ℤ) ≤ 0
  omega

theorem encode_last (I : ∀ k, S k) (L R : Frames S) (u : Table w kind S)
    (e : Edge N) (j : S (kind e)) :
    encode I L R 0 0 0 u e (last _ _) j =
      (R (kind e) j).symm (u e (last _ _) j) := by
  rw [encode_apply, width_zero, inv_one, one_smul, localFrame, ite_eq_right]
  change ¬(w (e.val+1):ℤ)+1 ≤ 0
  omega

private theorem form_eq (P : Plane →L[ℝ] ℝ) (E : Plane ≃L[ℝ] Plane) (x : Plane) :
    P x = P (E (1,0)) * (E.symm x).1 + P (E (0,1)) * (E.symm x).2 := by
  have hx : E.symm x = (E.symm x).1 • ((1,0) : Plane) +
      (E.symm x).2 • ((0,1) : Plane) := by
    ext <;> simp
  conv => lhs; rw [← E.apply_symm_apply x, hx]
  simp only [map_smul, map_add, smul_eq_mul]
  ring

private theorem form_bound {a c u s d : ℝ} (hη : 0 < η)
    (hH : η⁻¹ ≤ H) (hc : η ≤ |c|)
    (hd : d = a*u+c*s) (hb : |d| ≤ B) :
    |s - (-a/c)*u| ≤ H * B := by
  have hcp := hη.trans_le hc
  have he := (line_row (a := 1) (b := a) one_pos (abs_pos.mp hcp) u s d).mp
    (by rw [one_mul, ← hd])
  rw [he, one_mul, abs_div, div_eq_inv_mul]
  have hi : |c|⁻¹ ≤ η⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hη hc
  exact mul_le_mul (hi.trans hH) hb (abs_nonneg _) ((inv_pos.mpr hη).le.trans hH)

theorem Defects.external {d : Ends kind S}
    (hd : Defects I L R A p u B)
    (hr : Rows I 0 0 (slopes I L R p) d (encode I L R 0 0 0 u))
    (hp : ProjectionGap I L R p η) (hη : 0 < η) (hH : η⁻¹ ≤ H)
    (e : Edge N) (j : S (kind e)) (hj : j ≠ I (kind e)) :
    ‖d e j‖ ≤ H * B := by
  obtain ⟨h₁,_,h₂,_⟩ := hp e j hj
  obtain ⟨hright,hleft⟩ := hd.lines e j hj
  rw [← hr.external hj, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [encode_last, encode_first]
  simp only [slopes, ite_eq_right hj]
  apply max_le
  · exact form_bound hη hH h₁
      ((form_eq _ (R (kind e) j) _).trans (add_comm _ _)) hright
  · exact form_bound hη hH h₂ (form_eq _ _ _) hleft

theorem Defects.adjacent (hd : Defects I L R A p u B) (hc : Shared I L R kind)
    (hH : 0 ≤ H) (hR : FrameBound R H) (e f : Edge N) (hef : f.val = e.val+1) :
    ‖encode I L R 0 0 0 u e (last _ _) (I (kind e)) -
      encode I L R 0 0 0 u f (first _ _) (I (kind f))‖ ≤ H * B := by
  rw [encode_last, encode_first, ← hc e f hef, ← map_sub]
  exact (hR _ _ _).2.trans (mul_le_mul_of_nonneg_left (hd.joins e f hef) hH)

theorem Defects.internal {d : Ends kind S}
    (hd : Defects I L R A p u B)
    (hr : Rows I 0 0 (slopes I L R p) d (encode I L R 0 0 0 u))
    (hc : Shared I L R kind) (hH : 1 ≤ H) (hR : FrameBound R H)
    (hB : 0 ≤ B) (e : Edge N) :
    ‖d e (I (kind e))‖ ≤ H * B := by
  have hH₀ := zero_le_one.trans hH
  have hB' := le_mul_of_one_le_left hB hH
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · by_cases he : e.val+1 < 4*N
    · have hef : (following e).val = e.val+1 := by simp only [following]; omega
      have hb := hd.adjacent hc hH₀ hR e (following e) hef
      have eq := (hr.adjacent_rows hef).1
      simp only [unitScale_zero, div_one, one_mul] at eq
      rw [← eq]
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hb
      exact (max_le_iff.mp hb).1
    · have he' : e.val+1 = 4*N := by omega
      rw [← hr.right he', encode_last]
      exact (hd.final e he').trans hB'
  · by_cases he : 0 < e.val
    · have hfe : e.val = (previous e).val+1 := by simp only [previous]; omega
      have hb := hd.adjacent hc hH₀ hR (previous e) e hfe
      have eq := (hr.adjacent_rows hfe).2
      simp only [unitScale_zero, div_one, one_mul] at eq
      rw [← eq]
      rw [norm_sub_rev, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hb
      exact (max_le_iff.mp hb).2
    · have he' : e.val = 0 := by omega
      rw [← hr.left he', encode_first]
      exact (hd.initial e he').trans hB'

theorem inverse_frame_bound (I : ∀ k, S k) (hH : 0 ≤ H)
    (hL : FrameBound L H) (hR : FrameBound R H) (k : K) (i : ℤ)
    (x : Space (S k)) :
    ‖(edgeFrame I L R 0 k i).symm x‖ ≤ H * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hH (norm_nonneg x))).2
  intro j
  have h := (hL.local_bound hR k i j (x j)).2.trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) hH)
  by_cases hi : i ≤ 0
  · simpa [edgeFrame, Profile.weightedFrame, Profile.frames, Profile.weight,
      Profile.exponent, localFrame, hi, block] using h
  · simpa [edgeFrame, Profile.weightedFrame, Profile.frames, Profile.weight,
      Profile.exponent, localFrame, hi, block] using h

theorem encode_lower (I : ∀ k, S k) (hH : 0 ≤ H)
    (hL : FrameBound L H) (hR : FrameBound R H) (u : Table w kind S) :
    ‖u‖ ≤ H * ‖encode I L R 0 0 0 u‖ := by
  let x := encode I L R 0 0 0 u
  have hn := mul_nonneg hH (norm_nonneg x)
  refine (pi_norm_le_iff_of_nonneg hn).2 fun e =>
    (pi_norm_le_iff_of_nonneg hn).2 fun i =>
      (pi_norm_le_iff_of_nonneg hn).2 fun j => ?_
  have hb : ‖x e i j‖ ≤ ‖x‖ := (norm_le_pi_norm _ _).trans
    ((norm_le_pi_norm _ _).trans (norm_le_pi_norm x _))
  have hh := (hL.local_bound hR (kind e) i.val j (x e i j)).1.trans
    (mul_le_mul_of_nonneg_left hb hH)
  unfold x at hh
  rw [encode_apply, width_zero, inv_one, one_smul, ContinuousLinearEquiv.apply_symm_apply] at hh
  exact hh

/-- A bound on the physical step defects gives a bound in the rows of
the normalized system, with a fixed loss for the frame change. -/
theorem Defects.step (hd : Defects I L R A p u B) (hH : 0 ≤ H)
    (hL : FrameBound L H) (hR : FrameBound R H)
    (e : Edge N) (i j : Times w e) (hij : j.val = i.val + 1) :
    ‖encode I L R 0 0 0 u e j -
      conjugate (A (kind e)) (edgeFrame I L R 0 (kind e)) i.val
        (encode I L R 0 0 0 u e i)‖ ≤ H * B := by
  have hh := (inverse_frame_bound I hH hL hR (kind e) (i.val + 1)
    (u e j - A (kind e) i.val (u e i))).trans
    (mul_le_mul_of_nonneg_left (hd.recurrence e i j hij) hH)
  simp only [encode, unitScale_zero, inv_one, one_smul, hij, conjugate_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [← map_sub]
  exact hh

theorem Defects.matrix_bound (hd : Defects I L R A p u B)
    (hc : Shared I L R kind) (hp : ProjectionGap I L R p η)
    (hη : 0 < η) (hH : 1 ≤ H) (hH' : η⁻¹ ≤ H) (hB : 0 ≤ B)
    (hL : FrameBound L H) (hR : FrameBound R H) :
    ‖(layout w kind).matrix S (fun k => conjugate (A k) (edgeFrame I L R 0 k))
      (boundary I w 0 0 (slopes I L R p)) (encode I L R 0 0 0 u)‖ ≤ H * B := by
  let x := encode I L R 0 0 0 u
  let F := fun k => conjugate (A k) (edgeFrame I L R 0 k)
  let P := boundary I w 0 0 (slopes I L R p)
  let y := (layout w kind).matrix S F P x
  have he : (layout w kind).matrix S F P x = y := rfl
  have hr := rows_of_matrix (I := I) (κ := 0) (J := 0) (z := slopes I L R p) he
  have hH₀ := zero_le_one.trans hH
  have hn := mul_nonneg hH₀ hB
  change ‖y‖ ≤ H * B
  refine (pi_norm_le_iff_of_nonneg hn).2 fun e =>
    (pi_norm_le_iff_of_nonneg hn).2 fun j => ?_
  by_cases hj : j.val = -(w e.val:ℤ)
  · have hfirst : j = first _ _ := Subtype.ext hj
    rw [hfirst]
    apply (pi_norm_le_iff_of_nonneg hn).2
    intro v
    by_cases hv : v = I (kind e)
    · subst v
      exact hd.internal hr hc hH hR hB e
    · exact hd.external hr hp hη hH' e v hv
  · have hj' : -(w e.val:ℤ) ≤ j.val ∧ j.val ≤ (w (e.val + 1):ℤ) + 1 := j.property
    let i : Times w e := ⟨j.val - 1, by omega, by omega⟩
    have hs : j.val = i.val + 1 := by simp [i]
    rw [← step_of_matrix he hs]
    exact hd.step hH₀ hL hR e i j hs

/-- A uniform a priori estimate in the unweighted supremum norm, allowing
an arbitrary terminal projection datum. No clock, scale, energy or label
assignment is used. -/
theorem estimate [Finite K]
    (hA : ∀ k, TrivialKernel (A k))
    (hL : ∀ k, Profile.AtMark (A k) (block (L k)) atBot μ)
    (hR : ∀ k, Profile.AtMark (A k) (block (R k)) atTop μ)
    (hμ : 0 < μ) (hη : 0 < η) (I : ∀ k, S k) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (w : ℕ → ℕ) (kind : Edge N → K), (∀ m, n ≤ w m) → Shared I L R kind →
    ∀ (p : Forms kind S) (u : Table w kind S) (B : ℝ),
      ProjectionGap I L R p η → 0 ≤ B → Defects I L R A p u B → ‖u‖ ≤ C * B := by
  obtain ⟨n,T,hT,hc,hct⟩ := common_threshold (regular_profiles hA hL hR
    le_rfl hμ I) (Real.exp_pos 0).le
  obtain ⟨H₀,hH₀,hL₀,hR₀⟩ := finite_frame_bound L R
  let H := max H₀ η⁻¹
  have hH : 1 ≤ H := hH₀.trans (le_max_left _ _)
  have hH' := zero_lt_one.trans_le hH
  have hL' : FrameBound L H := hL₀.mono (le_max_left _ _)
  have hR' : FrameBound R H := hR₀.mono (le_max_left _ _)
  have htol := tol_pos n
  refine ⟨n,H * ((tol n)⁻¹ * H), by positivity, ?_⟩
  intro N w kind hw hshare p u B hp hB hd
  let F := fun k => conjugate (A k) (edgeFrame I L R 0 k)
  let P := boundary I w 0 0 (slopes I L R p)
  let x := encode I L R 0 0 0 u
  have hb : ‖P‖ ≤ Real.exp 0 := boundary_bound I w le_rfl 0 _ (hp.slope_bound hη)
  have hs := (add_le_add (le_refl (tol n)) (mul_le_mul_of_nonneg_right hb hT.le)).trans hc
  have hl := (layout w kind).lower S F P x hT (long_of_waits kind hw) hct hs
  have hbudget := hd.matrix_bound hshare hp hη hH (le_max_right _ _) hB hL' hR'
  have hnorm := (le_inv_mul_iff₀ htol).mpr (hl.trans hbudget)
  refine (encode_lower I hH'.le hL' hR' u).trans ?_
  exact (mul_le_mul_of_nonneg_left hnorm hH'.le).trans_eq (by ring)

end Kirchhoff.Gevrey.ActiveInverse
