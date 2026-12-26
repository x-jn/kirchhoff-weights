module

public import Kirchhoff.Gevrey.AlignedClock
public import Kirchhoff.Gevrey.ClippingFixed

@[expose] public section

/-!
# A passive comparison with insertions on both clocks

Transport each right-hand value to the final left-hand time using the
actual left product. Inserted steps on the left act on a fixed test
vector. Those on the right are estimated by their actual increments.
The argument works in either direction of time. It pays the subpath
bound once, including when the two lists have skips at different marks.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ComparePassive

open Cascade Cascade.Trial Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : ℕ → E ≃L[ℝ] E} {a b t : ℕ} {M R η : ℝ}

/-- Every transfer from between the two endpoint stamps to the target. -/
def ToEnd (A : ℕ → E ≃L[ℝ] E) (a t : ℕ) (M : ℝ) : Prop :=
  ∀ i ∈ Set.uIcc a t, ∀ z, ‖move A i t z‖ ≤ M * ‖z‖

theorem move_one (A : ℕ → E ≃L[ℝ] E) (i t : ℕ) (z : E) :
    move A (i+1) t (A i z) = move A i t z := by
  have h := move_cancel A i (i+1) t z
  rwa [move_succ,move_self] at h

omit [NormedSpace ℝ E] in
theorem increments (f : ℕ → E) (c : ℕ → ℝ) (h : a ≤ b)
    (hi : ∀ i ∈ Ico a b, ‖f (i+1) - f i‖ ≤ c i) :
    ‖f b - f a‖ ≤ ∑ i ∈ Ico a b, c i := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f b) _).trans
    rw [add_comm _ (c b)]
    exact add_le_add (hi b (mem_Ico.mpr ⟨h,Nat.lt_succ_self b⟩))
      (ih fun i hi' => hi _ (mem_Ico.mpr
        ⟨(mem_Ico.mp hi').1, (mem_Ico.mp hi').2.trans (Nat.lt_succ_self _)⟩))

private theorem skip_left (hM : 0 ≤ M) (ha : a ≤ b) (z : E)
    (hb : ∀ i ∈ Set.Icc a b, ∀ u, ‖move A i t u‖ ≤ M * ‖u‖)
    (h : ∀ i ∈ Ico a b, ‖A i z - z‖ ≤ η) :
    ‖move A b t z - move A a t z‖ ≤ M * ((b-a : ℕ) * η) := by
  apply (increments (fun i => move A i t z) (fun _ => M * η) ha ?_).trans_eq
  · rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    ring
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  rw [← move_one A i t z, norm_sub_rev, ← map_sub]
  exact (hb (i+1) ⟨by omega,hu⟩ _).trans (mul_le_mul_of_nonneg_left (h _ hi) hM)

/-- Compare a matched step followed by the inserted steps, all viewed
at the same final time. The transfer on the right is applied only to its
actual input. -/
theorem step_cost {x y : E} {T : E ≃L[ℝ] E} {δ ε : ℝ} {i j : ℕ}
    (hM : 0 ≤ M) (hij : i < j) (hx : ‖x‖ ≤ R)
    (hm : ∀ k ∈ Set.Icc (i+1) j, ∀ z, ‖move A k t z‖ ≤ M * ‖z‖)
    (hs : ∀ k ∈ Ico (i+1) j, ‖A k y - y‖ ≤ η)
    (hr : ‖y - T x‖ ≤ ε)
    (hd : ‖(A i).toContinuousLinearMap - T.toContinuousLinearMap‖ ≤ δ) :
    ‖move A j t y - move A i t x‖ ≤
      M * (δ * R + (j - (i+1) : ℕ) * η + ε) := by
  have he : ‖T x - A i x‖ ≤ δ * R := by
    rw [norm_sub_rev]
    exact (((A i).toContinuousLinearMap - T.toContinuousLinearMap).le_opNorm x).trans
      (mul_le_mul hd hx (norm_nonneg _) ((norm_nonneg _).trans hd))
  have hu : ‖y - A i x‖ ≤ ε + δ * R :=
    (norm_sub_le_norm_sub_add_norm_sub _ (T x) _).trans (add_le_add hr he)
  have hv : ‖move A (i+1) t y - move A i t x‖ ≤ M * (ε + δ * R) := by
    rw [← move_one A i t x, ← map_sub]
    exact (hm _ ⟨le_rfl,hij⟩ _).trans (mul_le_mul_of_nonneg_left hu hM)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (move A (i+1) t y) _).trans
    ((add_le_add (skip_left hM hij y hm hs) hv).trans_eq (by ring))

omit [NormedSpace ℝ E] in
theorem increments_both (f : ℕ → E) (c : ℕ → ℝ)
    (hi : ∀ i ∈ Ico (min a b) (max a b), ‖f (i+1) - f i‖ ≤ c i) :
    ‖f b - f a‖ ≤ ∑ i ∈ Ico (min a b) (max a b), c i := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h] at hi ⊢
    exact increments f c h hi
  · rw [min_eq_right h,max_eq_left h] at hi ⊢
    rw [norm_sub_rev]
    exact increments f c h hi

/-- General path estimate. The comparison interval may point backwards.
Only the product of the first path needs to be estimated. -/
theorem telescope {p q : ℕ → ℕ} {x y : ℕ → E} {δ : ℕ → ℝ}
    (hM : 0 ≤ M) (hp : StrictMono p)
    (hm : ToEnd A (p a) (p b) M)
    (hx : x b = move A (p a) (p b) (x a))
    (hy : ∀ i ∈ Ico (min a b) (max a b), ‖y i‖ ≤ R ∧ ‖y (i+1)‖ ≤ R)
    (hs : ∀ i ∈ Ico (min a b) (max a b), ∀ k ∈ Ico (p i + 1) (p (i+1)),
      ∀ z : E, ‖z‖ ≤ R → ‖A k z - z‖ ≤ η)
    (hr : ∀ i ∈ Ico (min a b) (max a b),
      ‖y (i+1) - B (q i) (y i)‖ ≤ (q (i+1) - (q i+1) : ℕ) * η)
    (hd : ∀ i ∈ Ico (min a b) (max a b),
      ‖(A (p i)).toContinuousLinearMap - (B (q i)).toContinuousLinearMap‖ ≤ δ i) :
    ‖x b - y b‖ ≤ M * (‖x a - y a‖ +
      ((∑ i ∈ Ico (min a b) (max a b), δ i) * R +
       (∑ i ∈ Ico (min a b) (max a b), ((p (i+1) - (p i+1) : ℕ) : ℝ)) * η +
       (∑ i ∈ Ico (min a b) (max a b), ((q (i+1) - (q i+1) : ℕ) : ℝ)) * η)) := by
  let f (i : ℕ) := move A (p i) (p b) (y i)
  let c (i : ℕ) := M * (δ i * R + (p (i+1) - (p i+1) : ℕ) * η +
    (q (i+1) - (q i+1) : ℕ) * η)
  have hi (i : ℕ) (hi : i ∈ Ico (min a b) (max a b)) :
      ‖f (i+1) - f i‖ ≤ c i := by
    refine step_cost hM (hp (Nat.lt_succ_self i)) (hy i hi).1 ?_
      (fun k hk => hs i hi k hk _ (hy i hi).2) (hr i hi) (hd i hi)
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    apply hm
    change min (p a) (p b) ≤ k ∧ k ≤ max (p a) (p b)
    rw [← hp.monotone.map_min, ← hp.monotone.map_max]
    exact ⟨(hp.monotone hl).trans (le_trans (Nat.le_succ _) hk.1), hk.2.trans (hp.monotone hu)⟩
  have hf := increments_both (a := a) (b := b) f c hi
  have hc : ‖x b - f a‖ ≤ M * ‖x a - y a‖ := by
    rw [hx, show f a = move A (p a) (p b) (y a) from rfl, ← map_sub]
    exact hm _ Set.left_mem_uIcc _
  have hb : f b = y b := move_self ..
  rw [hb,norm_sub_rev] at hf
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f a) _).trans
    ((add_le_add hc hf).trans_eq (by simp only [c, sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]; ring))

section Clocks

open Aligned

variable {m W L N N' : ℕ} {w v v' : ℕ → ℕ}
  (P : Plan m W L N w v) (Q : Plan m W L N' w v')

/-- On every interval each genuine clock inserts at most eight windows
of steps. The contribution of unmatched steps is independent of the
number of generations traversed. -/
theorem aligned {x y : ℕ → E} {δ : ℕ → ℝ} {S : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hm : ToEnd A (P.clock a) (P.clock b) M)
    (hx : x b = move A (P.clock a) (P.clock b) (x a))
    (hy : ∀ i ∈ Ico (min a b) (max a b), ‖y i‖ ≤ R ∧ ‖y (i+1)‖ ≤ R)
    (hs : ∀ i ∈ Ico (min a b) (max a b),
      ∀ k ∈ Ico (P.clock i + 1) (P.clock (i+1)),
      ∀ z : E, ‖z‖ ≤ R → ‖A k z - z‖ ≤ η)
    (hr : ∀ i ∈ Ico (min a b) (max a b),
      ‖y (i+1) - B (Q.clock i) (y i)‖ ≤ (Q.skips i : ℝ) * η)
    (hd : ∀ i ∈ Ico (min a b) (max a b),
      ‖(A (P.clock i)).toContinuousLinearMap - (B (Q.clock i)).toContinuousLinearMap‖ ≤ δ i)
    (hc : (∑ i ∈ Ico (min a b) (max a b), δ i) ≤ S) :
    ‖x b - y b‖ ≤ M * (‖x a - y a‖ + (S * R + 16 * W * η)) := by
  apply (telescope hM P.clock_strictMono hm hx hy hs hr hd).trans
  have hu : (∑ i ∈ Ico (min a b) (max a b), (P.skips i : ℝ)) ≤ 8 * W := by
    exact_mod_cast P.sum_skips (min a b) (max a b)
  have hv : (∑ i ∈ Ico (min a b) (max a b), (Q.skips i : ℝ)) ≤ 8 * W := by
    exact_mod_cast Q.sum_skips (min a b) (max a b)
  apply mul_le_mul_of_nonneg_left _ hM
  apply add_le_add_right
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc hR)
    (mul_le_mul_of_nonneg_right hu hη)) (mul_le_mul_of_nonneg_right hv hη)).trans_eq (by ring)

end Clocks

#print axioms aligned

end Kirchhoff.Gevrey.ComparePassive
