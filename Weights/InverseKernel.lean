module

public import Kirchhoff.Cascade.WeightedProfiles

@[expose] public section

/-!
# The kernel in moving exponential weights

The split coordinates are those of the active return near a mark.
The number L bounds both adjacent ratios of a positive temporal weight.
A strict margin q L < 1 on the tails excludes solutions that grow as
fast as that weight. The only condition used at the flight is the
ordinary, unweighted trivial kernel.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse Filter Set
open scoped Topology

/-- Adjacent quotients in both directions are at most L. -/
structure Admissible (w : ℤ → ℝ) (L : ℝ) : Prop where
  pos : ∀ i, 0 < w i
  forward : ∀ i, w (i+1) ≤ L * w i
  backward : ∀ i, w i ≤ L * w (i+1)

variable {J : Type*} [Fintype J] {L q d : ℝ} {w : ℤ → ℝ}
    {A : ℤ → Operator J} {D : Operator J}

/-- Multiplication by the reciprocal receiving scale changes the recurrence. -/
def scaled (A : ℤ → Operator J) (w : ℤ → ℝ) (i : ℤ) : Operator J :=
  (w i / w (i+1)) • A i

@[simp] theorem scaled_apply (A : ℤ → Operator J) (w : ℤ → ℝ) (i : ℤ) (z : Space J) :
    scaled A w i z = (w i / w (i+1)) • A i z := rfl

/-- Stable coordinates are propagated forward, unstable ones backward.
The error is measured against the entire input vector. -/
def Near (D : Operator J) (q d : ℝ) : Prop :=
  ∀ (z : Space J) (j : J),
    |(D z j).2| ≤ q * |(z j).2| + d * ‖z‖ ∧
    |(z j).1| ≤ q * |(D z j).1| + d * ‖z‖

/-- A bounded-kernel test and separate, quantitative tail hypotheses. -/
structure Hyperbolic (A : ℤ → Operator J) (L : ℝ) : Prop where
  kernel : TrivialKernel A
  tails : ∃ q : ℝ, 0 ≤ q ∧ q * L < 1 ∧
    ∀ d : ℝ, 0 < d → ∃ N : ℕ, ∀ i : ℤ, i ≤ -(N : ℤ) ∨ (N : ℤ) ≤ i → Near (A i) q d

theorem Near.scaled (h : Near (A i) q d) (hL : 1 ≤ L)
    (hq : 0 ≤ q) (hd : 0 ≤ d) (hw : Admissible w L) :
    Near (scaled A w i) (q * L) (d * L) := by
  intro z j
  have hwp := hw.pos i
  have hwn := hw.pos (i+1)
  have hr : 0 < w i / w (i+1) := div_pos hwp hwn
  have hr₁ : w i / w (i+1) ≤ L := (div_le_iff₀ hwn).2 (hw.backward i)
  have hr₂ : 1 ≤ L * (w i / w (i+1)) := by
    rw [← mul_div_assoc, le_div_iff₀ hwn, one_mul]
    exact hw.forward i
  obtain ⟨hs,hu⟩ := h z j
  simp only [scaled_apply, Pi.smul_apply, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
    abs_mul, abs_of_pos hr]
  constructor
  · calc
      _ ≤ L * (q * |(z j).2| + d * ‖z‖) :=
        mul_le_mul hr₁ hs (abs_nonneg _) (zero_le_one.trans hL)
      _ = _ := by ring
  · apply hu.trans
    apply add_le_add
    · rw [show q * L * (w i / w (i+1) * |(A i z j).1|) =
          L * (w i / w (i+1)) * (q * |(A i z j).1|) by ring]
      exact le_mul_of_one_le_left (mul_nonneg hq (abs_nonneg _)) hr₂
    · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd hL) (norm_nonneg _)

/-- On either tail a state is bounded by a strict fraction of the
largest norm among it and its immediate neighbors. -/
private theorem no_peak (h₀ : Near (A (i-1)) q d) (h₁ : Near (A i) q d)
    (hq : 0 ≤ q) (hd : 0 ≤ d) (x : ℤ → Space J)
    (he : ∀ k, x (k+1) = A k (x k)) :
    ‖x i‖ ≤ (q+d) * max ‖x (i-1)‖ (max ‖x i‖ ‖x (i+1)‖) := by
  let B := max ‖x (i-1)‖ (max ‖x i‖ ‖x (i+1)‖)
  have hl : ‖x (i-1)‖ ≤ B := le_max_left _ _
  have hm : ‖x i‖ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hr : ‖x (i+1)‖ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hpos : 0 ≤ (q+d) * B := mul_nonneg (add_nonneg hq hd) ((norm_nonneg _).trans hm)
  apply (pi_norm_le_iff_of_nonneg hpos).2
  intro j
  have hleft := (h₀ (x (i-1)) j).1
  have hright := (h₁ (x i) j).2
  rw [← he, sub_add_cancel] at hleft
  rw [← he] at hright
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  exact max_le
    (hright.trans (add_le_add
      (mul_le_mul_of_nonneg_left ((coord_le _ _).1.trans hr) hq)
      (mul_le_mul_of_nonneg_left hm hd)))
    (hleft.trans (add_le_add
      (mul_le_mul_of_nonneg_left ((coord_le _ _).2.trans hl) hq)
      (mul_le_mul_of_nonneg_left hl hd)))

private theorem larger_neighbor {x : ℤ → Space J} (i : ℤ) {c : ℝ} (hc : 0 ≤ c)
    (hc' : c < 1) (hi : 0 < ‖x i‖)
    (hm : ‖x i‖ ≤ c * max ‖x (i-1)‖ (max ‖x i‖ ‖x (i+1)‖)) :
    ∃ k : ℤ, (k = i-1 ∨ k = i+1) ∧ ‖x i‖ ≤ c * ‖x k‖ := by
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc] at hm
  rcases le_max_iff.mp hm with h|h
  · exact ⟨i-1,Or.inl rfl,h⟩
  · rcases le_max_iff.mp h with h|h
    · exact False.elim ((mul_lt_of_lt_one_left hi hc').not_ge h)
    · exact ⟨i+1,Or.inr rfl,h⟩

/-- Supremum over the indices above the central bound. Each such
index would have a still larger neighbor, also after division by w. -/
private theorem bounded_of_no_peak {x z : ℤ → Space J} {M B c : ℝ}
    (hL : 1 ≤ L) (hw : Admissible w L) (hB : 0 ≤ B)
    (hz : ∀ i, ‖z i‖ ≤ M) (hx : ∀ i, ‖x i‖ = w i * ‖z i‖)
    (hc : 0 ≤ c) (hc' : c * L < 1)
    (hp : ∀ i, B < ‖x i‖ → ‖x i‖ ≤ c * max ‖x (i-1)‖ (max ‖x i‖ ‖x (i+1)‖)) :
    ∀ i, ‖x i‖ ≤ B := by
  intro i
  by_contra! hi
  let S := {t : ℝ | ∃ k : ℤ, B < ‖x k‖ ∧ t = ‖z k‖}
  have hmem : ‖z i‖ ∈ S := ⟨i,hi,rfl⟩
  have hb : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k,_,rfl⟩
    exact hz k
  have hs : 0 < sSup S := by
    have hxi := hB.trans_lt hi
    rw [hx] at hxi
    exact (pos_of_mul_pos_right hxi (hw.pos i).le).trans_le (le_csSup hb hmem)
  have hc₀ : c < 1 := (le_mul_of_one_le_right hc hL).trans_lt hc'
  have hsup : sSup S ≤ c * L * sSup S := by
    apply csSup_le ⟨_,hmem⟩
    rintro _ ⟨m,hm,rfl⟩
    obtain ⟨k,hk,he⟩ := larger_neighbor m hc hc₀ (hB.trans_lt hm) (hp m hm)
    have hk' : B < ‖x k‖ :=
      (hm.trans_le he).trans_le (mul_le_of_le_one_left (norm_nonneg _) hc₀.le)
    have hratio : w k ≤ L * w m := by
      rcases hk with rfl | rfl
      · simpa using hw.backward (m-1)
      · exact hw.forward m
    apply le_of_mul_le_mul_left _ (hw.pos m)
    rw [← hx]
    exact he.trans (calc
      c * ‖x k‖ = c * (w k * ‖z k‖) := by rw [hx]
      _ ≤ c * (L * w m * sSup S) := mul_le_mul_of_nonneg_left
        (mul_le_mul hratio (le_csSup hb ⟨k,hk',rfl⟩) (norm_nonneg _)
          (mul_nonneg (zero_le_one.trans hL) (hw.pos _).le)) hc
      _ = _ := by ring)
  exact (mul_lt_of_lt_one_left hs hc').not_ge hsup

theorem Hyperbolic.scaled_kernel (h : Hyperbolic A L) (hL : 1 ≤ L)
    (hw : Admissible w L) : TrivialKernel (scaled A w) := by
  rintro z ⟨M,hM⟩ hz
  let x : ℤ → Space J := fun i => w i • z i
  have hx (i : ℤ) : ‖x i‖ = w i * ‖z i‖ := by
    rw [show x i = w i • z i from rfl, norm_smul, Real.norm_of_nonneg (hw.pos i).le]
  have he (i : ℤ) : x (i+1) = A i (x i) := by
    simp only [x,hz i,scaled_apply,map_smul,smul_smul]
    rw [mul_div_cancel₀ _ (hw.pos _).ne']
  obtain ⟨q,hq,hq',hnear⟩ := h.tails
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨c,hc,hc'⟩ := exists_between (show q < 1 / L from (lt_div_iff₀ hL₀).2 hq')
  have hd := sub_pos.mpr hc
  obtain ⟨N,hN⟩ := hnear _ hd
  obtain ⟨B,hB⟩ := ((finite_Icc (-(N:ℤ)) (N:ℤ)).image (fun i => ‖x i‖)).bddAbove
  have hB₀ : 0 ≤ B := (norm_nonneg (x 0)).trans (hB ⟨0,⟨by omega,by omega⟩,rfl⟩)
  have bound : ∀ i, ‖x i‖ ≤ B := by
    apply bounded_of_no_peak hL hw hB₀ hM hx (hq.trans hc.le) ((lt_div_iff₀ hL₀).mp hc')
    intro i hi
    have hh : i ∉ Icc (-(N:ℤ)) (N:ℤ) := fun hi' => hi.not_ge (hB ⟨i,hi',rfl⟩)
    simp only [mem_Icc] at hh
    have hp := no_peak (hN (i-1) (by omega)) (hN i (by omega)) hq hd.le x he
    rwa [add_sub_cancel] at hp
  intro i
  have hxi := h.kernel x ⟨B,bound⟩ he i
  exact (smul_eq_zero.mp hxi).resolve_left (hw.pos _).ne'

end Kirchhoff.Weights.Inverse
