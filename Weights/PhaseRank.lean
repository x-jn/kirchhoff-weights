module

public import Weights.PhaseTransfer

@[expose] public section

/-!
# A chronological chain of rank-one and invertible factors

The elliptic factors can be actual propagators and need not be powers
of a single matrix. This version allows independent incoming and
outgoing counts and any terminal mark. Gaps are classified at the
half-stay level before converting the scalar bounds to test scores.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.BandLimit Finset

local instance : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩

variable {i : Label} {K M r s a b : ℕ} {E : Label → ℕ → Prop}
    {f : ℕ → Op} {v : ℕ → Plane} {w : ℕ → Row} {δ B η : ℝ}

/-- Internal gluing at one hyperbolic mark, or a test between two marks. -/
theorem gap_cases (g : Gap (retained K M) E i r s) :
    (∃ m, 0 < m ∧ r = 2*m-1 ∧ s = 2*m) ∨
      ∃ a b, r = 2*a ∧ s = 2*b-1 ∧ MarkTest K E i a b ∧ b ≤ M := by
  have hlt := g.lt
  have h : r % 2 = 1 ∧ s = r+1 ∨ r % 2 = 0 ∧ s % 2 = 1 := by
    rcases (Nat.succ_le_of_lt hlt).eq_or_lt with h|h
    · omega
    exact Or.inr (g.parity h)
  rcases h with h|h
  · exact Or.inl ⟨s/2,by omega,by omega,by omega⟩
  · have hr : r = 2*(r/2) := by omega
    have hs : s = 2*((s+1)/2)-1 := by omega
    refine Or.inr ⟨_,_,hr,hs,retained_gap_iff.mp ?_⟩
    rw [← hr,← hs]
    exact g

/-- Rank-one gluing with the actual matrices on elliptic halves. -/
theorem chain_lower
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hyp : ∀ j, j/2 ∈ retained K M i → E i (halfMark j) →
      f j = rank (v j) (w j) ∧ δ ≤ ‖rank (v j) (w j)‖)
    (ell : ∀ j, j/2 ∈ retained K M i → ¬E i (halfMark j) → Lower δ (f j))
    (gap : ∀ j k, Gap (retained K M) E i j k →
      δ * ‖w k‖ * ‖v j‖ ≤ |w k (segment f (j+1) (k-(j+1)) (v j))|)
    (cov : ∀ j, a ≤ j → j < a+b → j/2 ∈ retained K M i) :
    δ^(2*b) ≤ ‖segment f a b‖ := by
  classical
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero => simp
    | succ b =>
      have last := cov (a+b) (by omega) (by omega)
      rw [segment_succ]
      by_cases hh : E i (halfMark (a+b))
      · obtain ⟨heq,hR⟩ := hyp _ last hh
        rw [heq]
        let S := (Ico a (a+b)).filter (fun j => E i (halfMark j))
        by_cases hS : S.Nonempty
        · let j := S.max' hS
          obtain ⟨hj₀,hjE⟩ := mem_filter.mp (max'_mem S hS)
          have hj : a ≤ j ∧ j < a+b := mem_Ico.mp hj₀
          have hg : Gap (retained K M) E i j (a+b) := by
            refine ⟨hj.2, fun t ht hu => cov t (by omega) (by omega), hjE, hh, ?_⟩
            intro t ht hu htE
            exact ht.not_ge (le_max' S t (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hu⟩,htE⟩))
          have hp := ih (j-a+1) (by omega) (fun t ht hu => cov t ht (by omega))
          have hs : segment f a b =
              segment f (j+1) (a+b-(j+1)) * segment f a (j-a+1) := by
            simpa only [show a+(j-a+1) = j+1 by omega,
              show j-a+1+(a+b-(j+1)) = b by omega] using
              (segment_add f a (j-a+1) (a+b-(j+1)))
          rw [hs]
          calc
            _ ≤ δ^(2*(j-a+1)+2) := pow_le_pow_of_le_one hδ.le hδ' (by omega)
            _ = δ * δ * δ^(2*(j-a+1)) := by rw [pow_add, pow_two, mul_comm]
            _ ≤ δ * ‖rank (v (a+b)) (w (a+b))‖ * ‖segment f a (j-a+1)‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hR hδ.le) hp
                (by positivity) (by positivity)
            _ ≤ _ := by
              rw [segment_succ, show a+(j-a) = j by omega,
                (hyp j (cov j hj.1 (by omega)) hjE).1, rank_right]
              exact rank_lower (gap j _ hg) _
        · have hInv : Lower (δ^b) (segment f a b) := by
            apply lower_segment hδ.le
            intro j hj hu
            exact ell _ (cov j hj (by omega)) (fun he =>
              hS ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,hu⟩,he⟩⟩)
          calc
            _ ≤ δ^(b+1) := pow_le_pow_of_le_one hδ.le hδ' (by omega)
            _ = δ^b * δ := pow_succ _ _
            _ ≤ _ := (mul_le_mul_of_nonneg_left hR (by positivity)).trans
              (hInv.right (by positivity) _)
      · have hp := ih b (by omega) (fun j hj hu => cov j hj (by omega))
        calc
          _ ≤ δ^(2*b+1) := pow_le_pow_of_le_one hδ.le hδ' (by omega)
          _ = δ * δ^(2*b) := pow_succ' _ _
          _ ≤ _ := (mul_le_mul_of_nonneg_left hp hδ.le).trans
            ((ell _ last hh).left hδ.le _)

/-- An absolute score bound becomes a relative one using only upper
bounds at the two endpoints. -/
theorem gap_relative {x : Plane} {y : Row} {P : Op}
    (hδ : 0 ≤ δ) (hcost : δ*B^2 ≤ η) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hscore : η ≤ |y (P x)|) : δ * ‖y‖ * ‖x‖ ≤ |y (P x)| := by
  rw [mul_assoc]
  rw [pow_two] at hcost
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul hy hx (norm_nonneg _) ((norm_nonneg _).trans hy)) hδ).trans
    (hcost.trans hscore)

private theorem no_defect {P : Op} {e : Plane} (he : ‖e‖ = 1)
    (h : ∀ x, orient.areaForm e (P x) = 0) : defect P e = 0 := by
  have he' : e ≠ 0 := norm_pos_iff.mp (by rw [he]; exact one_pos)
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (mem_span_of_area_zero he' (h x))
  rw [defect_apply, ← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  simp

/-- At the inner end of a past band the last factor has the prescribed image. -/
theorem past_defect {e x : Plane} {y : Row} (he : ‖e‖ = 1)
    (h : f (a+b) = rank x y) (hi : e ∈ LinearMap.range (rank x y).toLinearMap) :
    defect (segment f a (b+1)) e = 0 := by
  apply no_defect he
  intro z
  obtain ⟨u,hu⟩ := hi
  rw [segment_succ, h, ← hu]
  change orient.areaForm (y u • x) (y (segment f a b z) • x) = 0
  simp [map_smul, Orientation.areaForm_apply_self]

/-- At the inner end of a future band the first chronological factor
annihilates e. Reversing the band turns its kernel into the image. -/
theorem future_defect {e : Plane} (he : ‖e‖ = 1) (hi : f a e = 0) (b : ℕ) :
    defect (adjugate (segment f a (b+1))) e = 0 := by
  apply no_defect he
  intro x
  rw [orient.areaForm_swap, area_adjugate, segment_succ_left,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hi, map_zero, map_zero,
    neg_zero]

end Kirchhoff.Weights.Phase
