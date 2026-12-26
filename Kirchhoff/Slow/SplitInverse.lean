module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Int
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Kirchhoff.Dynamics.LinearInverse

@[expose] public section

/-!
# Bilateral difference operators with hyperbolic limits

In adapted coordinates, propagate stable components forwards and unstable
components backwards. Outside a finite set of rows this update contracts
the supremum norm. Deleting the exceptional rows from the update gives
an invertible model. Restoring them is a finite-dimensional correction,
where injectivity suffices. The bounded inverse theorem then supplies
an estimate independent of the forcing.

This argument works for different adapted bases at the two ends. It applies
to both the limiting two-dimensional slow problem and fixed-detuning
four-dimensional section maps.
-/

noncomputable section

open Filter Function
open scoped Topology BoundedContinuousFunction

namespace Kirchhoff.Slow.SplitInverse

abbrev Paths (W : Type*) [NormedAddCommGroup W] := ℤ →ᵇ W
abbrev Op (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] := W →L[ℝ] W
abbrev Frame (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] := W ≃L[ℝ] W

section FiniteRows

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### A finite number of exceptional equations -/

def rows (f : Paths W → ℤ → W) (C : ℝ)
    (h : ∀ x k, ‖f x k‖ ≤ C * ‖x‖)
    (ha : ∀ x y k, f (x+y) k = f x k + f y k)
    (hs : ∀ (r : ℝ) x k, f (r • x) k = r • f x k) : Paths W →L[ℝ] Paths W :=
  let F : Paths W →ₗ[ℝ] Paths W :=
    { toFun := fun x ↦ .ofNormedAddCommGroup (f x) (continuous_of_discreteTopology) _ (h x)
      map_add' := fun x y ↦ BoundedContinuousFunction.ext (ha x y)
      map_smul' := fun r x ↦ BoundedContinuousFunction.ext (hs r x) }
  F.mkContinuous C (fun x ↦ BoundedContinuousFunction.norm_le_of_nonempty.mpr (h x))

private def supported (J : Set ℤ) : Submodule ℝ (Paths W) where
  carrier := {x | ∀ k ∉ J, x k = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {x y} hx hy k hk := by
    change x k + y k = 0
    rw [hx k hk, hy k hk, zero_add]
  smul_mem' r x hx k hk := by
    change r • x k = 0
    rw [hx k hk, smul_zero]

variable [FiniteDimensional ℝ W]

private theorem finite_supported {J : Set ℤ} (hJ : J.Finite) :
    FiniteDimensional ℝ (supported (W := W) J) := by
  let : Fintype J := hJ.fintype
  let R : supported (W := W) J →ₗ[ℝ] (J → W) :=
    { toFun := fun x k ↦ x.1 k.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine FiniteDimensional.of_injective R ?_
  intro x y he
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro k
  by_cases hk : k ∈ J
  · exact congrFun he ⟨k,hk⟩
  · rw [x.2 k hk,y.2 k hk]

/-- An injective finite-row perturbation of an isomorphism is onto. -/
theorem onto_of_finite_rows (L : Paths W →L[ℝ] Paths W) (hL : Injective L)
    (U : Paths W ≃L[ℝ] Paths W) (hag : ∀ᶠ k in cofinite, ∀ x, L x k = U x k) :
    Surjective L := by
  let J := {k | ¬ ∀ x, L x k = U x k}
  have hJ : J.Finite := eventually_cofinite.mp hag
  have := finite_supported (W := W) hJ
  let F := L.toLinearMap.comp U.symm.toLinearEquiv.toLinearMap
  have hout (x : Paths W) (k : ℤ) (hk : k ∉ J) : F x k = x k := by
    have he : ∀ y, L y k = U y k := not_not.mp hk
    change L (U.symm x) k = x k
    rw [he, U.apply_symm_apply]
  have hF : ∀ x ∈ supported (W := W) J, F x ∈ supported (W := W) J := by
    intro x hx k hk
    rw [hout x k hk, hx k hk]
  have hi : Injective (F.restrict hF) := by
    intro x y hxy
    exact Subtype.ext (U.symm.injective (hL (congrArg Subtype.val hxy)))
  intro y
  have hr : y - F y ∈ supported (W := W) J := by
    intro k hk
    change y k - F y k = 0
    rw [hout y k hk, sub_self]
  let R : supported (W := W) J →ₗ[ℝ] supported (W := W) J := F.restrict hF
  have hs : Surjective R := LinearMap.surjective_of_injective (K := ℝ) (V := supported (W := W) J)
    (f := R) hi
  obtain ⟨z,hz⟩ := hs ⟨_,hr⟩
  have hz' : F z = y - F y := congrArg Subtype.val hz
  refine ⟨U.symm (z + y), ?_⟩
  change F (z + y) = y
  rw [map_add, hz', sub_add_cancel]

variable [CompleteSpace W]

/-- It suffices that the defect of the identity be contractive in the tail rows. -/
theorem onto_of_tail_estimate (L : Paths W →L[ℝ] Paths W) (hL : Injective L)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ᶠ k in cofinite, ∀ x : Paths W, ‖x k - L x k‖ ≤ q * ‖x‖) :
    Surjective L := by
  classical
  let good (k : ℤ) := ∀ x : Paths W, ‖x k - L x k‖ ≤ q * ‖x‖
  let f (x : Paths W) (k : ℤ) := if good k then x k - L x k else 0
  have hb (x : Paths W) (k : ℤ) : ‖f x k‖ ≤ q * ‖x‖ := by
    by_cases hg : good k
    · simpa only [f, ite_eq_left hg] using hg x
    · simpa only [f, ite_eq_right hg, norm_zero] using mul_nonneg hq (norm_nonneg x)
  have ha (x y : Paths W) (k : ℤ) : f (x+y) k = f x k + f y k := by
    by_cases hg : good k <;> simp [f, hg, add_sub_add_comm]
  have hs (r : ℝ) (x : Paths W) (k : ℤ) : f (r • x) k = r • f x k := by
    by_cases hg : good k <;> simp [f, hg, smul_sub]
  let K := rows f q hb ha hs
  have hk : ‖K‖ < 1 :=
    lt_of_le_of_lt (K.opNorm_le_bound hq
      (fun x ↦ BoundedContinuousFunction.norm_le_of_nonempty.mpr (hb x))) hq1
  have hij : Bijective (1 - K : Paths W →L[ℝ] Paths W) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_one_sub_of_norm_lt_one hk)
  let U := ContinuousLinearEquiv.ofBijective (1 - K)
    (LinearMap.ker_eq_bot.mpr hij.1) (LinearMap.range_eq_top.mpr hij.2)
  apply onto_of_finite_rows L hL U
  filter_upwards [h] with k hg
  intro x
  change L x k = x k - f x k
  rw [show f x k = x k - L x k from ite_eq_left hg, sub_sub_cancel]

end FiniteRows

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-! ### Estimates in the coordinates at one end -/

/-- The kernel condition is on the ordinary sup norm, with no imposed decay. -/
def NoKernel (A : ℤ → Op (X × Y)) : Prop :=
  ∀ z : ℤ → X × Y, (∃ C : ℝ, ∀ n, ‖z n‖ ≤ C) →
    (∀ n, z (n+1) = A n (z n)) → z = 0

/-- In the limiting basis the first component propagates backwards
by the strict contraction U, and the second forwards by S. -/
def SaddleEnd (A : ℤ → Op (X × Y)) (l : Filter ℤ) : Prop :=
  ∃ (T : Op (X × Y)) (E : Frame (X × Y)) (U : Op X) (S : Op Y),
    Tendsto A l (𝓝 T) ∧ ‖U‖ < 1 ∧ ‖S‖ < 1 ∧ ∀ x : X × Y,
      U (E.symm (T (E x))).1 = x.1 ∧ (E.symm (T (E x))).2 = S x.2

/-- Uniform control of the two rows of a step in a fixed end basis. -/
def RowsAt (A : Op (X × Y)) (E : Frame (X × Y)) (U : Op X) (q : ℝ) : Prop :=
  ∀ x y : X × Y,
    ‖x.1 + U (y.1 - (E.symm (A (E x))).1)‖ ≤ q * max ‖x‖ ‖y‖ ∧
    ‖(E.symm (A (E x))).2‖ ≤ q * ‖x‖

/-- The operator-norm error in a fixed basis tends to zero, without a common
bound on the condition numbers of different limiting problems. -/
theorem eventually_close {A : ℤ → Op (X × Y)} {l : Filter ℤ} {T : Op (X × Y)}
    (h : Tendsto A l (𝓝 T)) (E : Frame (X × Y)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, ∀ x, ‖E.symm (A n (E x)) - E.symm (T (E x))‖ ≤ δ * ‖x‖ := by
  let B := E.toContinuousLinearMap
  let C := E.symm.toContinuousLinearMap
  have he : Tendsto (fun n ↦ ‖C‖ * ‖A n - T‖ * ‖B‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := ‖C‖)).mul (h.sub_const T).norm).mul
      (tendsto_const_nhds (x := ‖B‖))
  filter_upwards [he.eventually (gt_mem_nhds hδ)] with n hn
  intro x
  rw [← map_sub]
  change ‖C ((A n - T) (B x))‖ ≤ δ * ‖x‖
  calc
    _ ≤ ‖C‖ * (‖A n - T‖ * (‖B‖ * ‖x‖)) :=
      C.le_opNorm_of_le ((A n - T).le_opNorm_of_le (B.le_opNorm x))
    _ = ‖C‖ * ‖A n - T‖ * ‖B‖ * ‖x‖ := by ring
    _ ≤ δ * ‖x‖ := mul_le_mul_of_nonneg_right (le_of_lt hn) (norm_nonneg _)

/-- The backward unstable recurrence and the forward stable recurrence
are simultaneously contracting sufficiently far along this end. -/
theorem eventually_rows {A : ℤ → Op (X × Y)} {l : Filter ℤ} {T : Op (X × Y)}
    (h : Tendsto A l (𝓝 T)) (E : Frame (X × Y)) {u : Op X} {s : Op Y}
    (hu : ‖u‖ < 1) (hs : ‖s‖ < 1)
    (hd : ∀ x : X × Y,
      u (E.symm (T (E x))).1 = x.1 ∧ (E.symm (T (E x))).2 = s x.2) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ᶠ n in l, RowsAt (A n) E u q := by
  let r := max ‖u‖ ‖s‖
  have hr : r < 1 := max_lt hu hs
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) (le_max_right _ _)
  let δ := (1-r)/2
  have hδ : 0 < δ := by unfold δ; linarith
  refine ⟨r + δ, add_nonneg hr0 hδ.le, by unfold δ; linarith, ?_⟩
  filter_upwards [eventually_close h E hδ] with n hn
  intro x y
  specialize hn x
  let z := E.symm (A n (E x))
  let w := E.symm (T (E x))
  have hx : ‖z.1 - w.1‖ ≤ δ * ‖x‖ := le_trans (norm_fst_le (z-w)) hn
  have hy : ‖z.2 - w.2‖ ≤ δ * ‖x‖ := le_trans (norm_snd_le (z-w)) hn
  constructor
  · have hux : u w.1 = x.1 := (hd x).1
    let m := max ‖x‖ ‖y‖
    have hm : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
    change ‖x.1 + u (y.1 - z.1)‖ ≤ _
    calc
      _ = ‖u y.1 - u (z.1 - w.1)‖ := by rw [map_sub, map_sub, hux]; congr 1; abel
      _ ≤ ‖u y.1‖ + ‖u (z.1 - w.1)‖ := norm_sub_le _ _
      _ ≤ r*m + 1*(δ*m) := by
        exact add_le_add
          ((u.le_opNorm_of_le ((norm_fst_le _).trans (le_max_right _ _))).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hm))
          ((u.le_opNorm_of_le (hx.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le))).trans
            (mul_le_mul_of_nonneg_right hu.le (mul_nonneg hδ.le hm)))
      _ = (r + δ) * m := by ring
  · change ‖z.2‖ ≤ _
    have hsy : w.2 = s x.2 := (hd x).2
    calc
      _ ≤ ‖z.2 - w.2‖ + ‖w.2‖ := norm_le_norm_sub_add _ _
      _ ≤ δ * ‖x‖ + r * ‖x‖ := by
        refine add_le_add hy ?_
        rw [hsy]
        exact (s.le_opNorm_of_le (norm_snd_le x)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = (r + δ) * ‖x‖ := by ring

/-! ### Difference, basis change and row operations on bounded sequences -/

theorem bounded_of_ends {A : ℤ → Op (X × Y)} (hl : SaddleEnd A atBot)
    (hr : SaddleEnd A atTop) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖A k‖ ≤ M := by
  obtain ⟨T₁, _, _, _, h₁, _⟩ := hl
  obtain ⟨T₂, _, _, _, h₂, _⟩ := hr
  have hb : IsBoundedUnder (· ≤ ·) cofinite (fun k ↦ ‖A k‖) := by
    refine ⟨max (‖T₁‖ + 1) (‖T₂‖ + 1), ?_⟩
    rw [eventually_map, Int.cofinite_eq, eventually_sup]
    constructor
    · filter_upwards [h₁.norm.eventually (gt_mem_nhds (lt_add_one ‖T₁‖))] with k hk
      exact (le_of_lt hk).trans (le_max_left _ _)
    · filter_upwards [h₂.norm.eventually (gt_mem_nhds (lt_add_one ‖T₂‖))] with k hk
      exact (le_of_lt hk).trans (le_max_right _ _)
  obtain ⟨M,hM⟩ := hb.bddAbove_range_of_cofinite
  have hM' (k : ℤ) : ‖A k‖ ≤ M := hM ⟨k,rfl⟩
  exact ⟨M,(norm_nonneg _).trans (hM' 0), hM'⟩

/-- The inhomogeneous term at index k+1 solves the equation at step k. -/
def difference (A : ℤ → Op (X × Y)) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ n, ‖A n‖ ≤ M) : Paths (X × Y) →L[ℝ] Paths (X × Y) :=
  rows (fun x k ↦ x k - A (k-1) (x (k-1))) (1+M)
    (by
      intro x k
      rw [add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (x.norm_coe_le_norm _)
        (((A (k-1)).le_of_opNorm_le (hA _) _).trans
          (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) hM))))
    (by intro x y k; simp [add_sub_add_comm])
    (by intro r x k; simp [smul_sub])

theorem difference_apply (A : ℤ → Op (X × Y)) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ n, ‖A n‖ ≤ M) (x : Paths (X × Y)) (k : ℤ) :
    difference A hM hA x k = x k - A (k-1) (x (k-1)) := rfl

theorem difference_injective {A : ℤ → Op (X × Y)} {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ n, ‖A n‖ ≤ M)
    (hk : NoKernel A) :
    Injective (difference A hM hA) := by
  intro x y hxy
  have h : difference A hM hA (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  have he (k : ℤ) : (x-y) (k+1) = A k ((x-y) k) := by
    have h0 : difference A hM hA (x-y) (k+1) = 0 := by rw [h]; rfl
    rwa [difference_apply, add_sub_cancel_right, sub_eq_zero] at h0
  have hz := hk (x-y) ⟨_,(x-y).norm_coe_le_norm⟩ he
  exact sub_eq_zero.mp (BoundedContinuousFunction.ext (fun k ↦ congrFun hz k))

private def basisMap (E : ℤ → Frame (X × Y)) {M : ℝ}
    (hE : ∀ k, ‖(E k).toContinuousLinearMap‖ ≤ M) : Paths (X × Y) →L[ℝ] Paths (X × Y) :=
  rows (fun x k ↦ E k (x k)) M
    (fun x k ↦ ((E k).toContinuousLinearMap.le_opNorm_of_le (x.norm_coe_le_norm k)).trans
      (mul_le_mul_of_nonneg_right (hE k) (norm_nonneg _)))
    (by intro x y k; simp)
    (by intro r x k; simp)

private theorem basisMap_injective {E : ℤ → Frame (X × Y)} {M : ℝ}
    (hE : ∀ k, ‖(E k).toContinuousLinearMap‖ ≤ M) : Injective (basisMap E hE) := by
  intro x y h
  exact BoundedContinuousFunction.ext fun k ↦ (E k).injective
    (congrArg (fun z : Paths (X × Y) ↦ z k) h)

private def rearrange (u : ℤ → Op X) (hu : ∀ k, ‖u k‖ < 1 ∧ Injective (u k)) :
    Paths (X × Y) →L[ℝ] Paths (X × Y) :=
  rows (fun x k ↦ (-(u k) (x (k+1)).1, (x k).2)) 1
    (by
      intro x k
      simp only [Prod.norm_def, norm_neg, one_mul, max_le_iff]
      refine ⟨?_, (norm_snd_le _).trans (x.norm_coe_le_norm _)⟩
      exact ((u k).le_opNorm_of_le ((norm_fst_le _).trans (x.norm_coe_le_norm _))).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hu k).1.le))
    (by intro x y k; simp [add_comm])
    (by intro r x k; simp)

private theorem rearrange_injective {u : ℤ → Op X}
    (hu : ∀ k, ‖u k‖ < 1 ∧ Injective (u k)) :
    Injective (rearrange (Y := Y) u hu) := by
  intro x y h
  apply BoundedContinuousFunction.ext
  intro k
  have h₁ : -(u (k-1)) (x (k-1+1)).1 = -(u (k-1)) (y (k-1+1)).1 :=
    congrArg (fun z : Paths (X × Y) ↦ (z (k-1)).1) h
  rw [sub_add_cancel, neg_inj] at h₁
  have h₂ := congrArg (fun z : Paths (X × Y) ↦ (z k).2) h
  exact Prod.ext ((hu _).2 h₁) h₂

/-! ### Conjugated system -/

/-- Apply the inverse basis at each output, and solve for each unstable
component using the next step. This preconditioner is injective. -/
private def pre (E : ℤ → Frame (X × Y)) (u : ℤ → Op X) {N : ℝ}
    (hi : ∀ k, ‖(E k).symm.toContinuousLinearMap‖ ≤ N)
    (hu : ∀ k, ‖u k‖ < 1 ∧ Injective (u k)) : Paths (X × Y) →L[ℝ] Paths (X × Y) :=
  (rearrange (Y := Y) u hu).comp (basisMap (fun k ↦ (E k).symm) hi)

private theorem pre_injective {E : ℤ → Frame (X × Y)} {u : ℤ → Op X} {N : ℝ}
    (hi : ∀ k, ‖(E k).symm.toContinuousLinearMap‖ ≤ N)
    (hu : ∀ k, ‖u k‖ < 1 ∧ Injective (u k)) : Injective (pre E u hi hu) :=
  (rearrange_injective (Y := Y) hu).comp (basisMap_injective (E := fun k ↦ (E k).symm) hi)

private def transformed (A : ℤ → Op (X × Y)) (E : ℤ → Frame (X × Y)) (u : ℤ → Op X) {M N C : ℝ}
    (hM : 0 ≤ M) (hA : ∀ k, ‖A k‖ ≤ M)
    (hb : ∀ k, ‖(E k).toContinuousLinearMap‖ ≤ C)
    (hi : ∀ k, ‖(E k).symm.toContinuousLinearMap‖ ≤ N)
    (hu : ∀ k, ‖u k‖ < 1 ∧ Injective (u k)) : Paths (X × Y) →L[ℝ] Paths (X × Y) :=
  (pre E u hi hu).comp ((difference A hM hA).comp (basisMap E hb))

private theorem transformed_apply {A : ℤ → Op (X × Y)} {E : ℤ → Frame (X × Y)} {u : ℤ → Op X}
    {M N C : ℝ} (hM : 0 ≤ M) (hA : ∀ k, ‖A k‖ ≤ M)
    (hb : ∀ k, ‖(E k).toContinuousLinearMap‖ ≤ C)
    (hi : ∀ k, ‖(E k).symm.toContinuousLinearMap‖ ≤ N)
    (hu : ∀ k, ‖u k‖ < 1 ∧ Injective (u k)) (x : Paths (X × Y)) (k : ℤ) :
    x k - transformed A E u hM hA hb hi hu x k =
    ((x k).1 + (u k) ((x (k+1)).1 - ((E (k+1)).symm (A k (E k (x k)))).1),
      ((E k).symm (A (k-1) (E (k-1) (x (k-1))))).2) := by
  change x k - (-(u k) ((E (k+1)).symm
    (E (k+1) (x (k+1)) - A (k+1-1) (E (k+1-1) (x (k+1-1))))).1,
    ((E k).symm (E k (x k) - A (k-1) (E (k-1) (x (k-1))))).2) = _
  apply Prod.ext <;> simp
  abel

private theorem transformed_bound {A : ℤ → Op (X × Y)} {E : ℤ → Frame (X × Y)} {u : ℤ → Op X}
    {M N C q : ℝ} (hM : 0 ≤ M) (hA : ∀ k, ‖A k‖ ≤ M)
    (hb : ∀ k, ‖(E k).toContinuousLinearMap‖ ≤ C)
    (hi : ∀ k, ‖(E k).symm.toContinuousLinearMap‖ ≤ N)
    (hu : ∀ k, ‖u k‖ < 1 ∧ Injective (u k)) (hq : 0 ≤ q) (x : Paths (X × Y)) (k : ℤ)
    (hnext : E (k+1) = E k) (hprev : E (k-1) = E k)
    (hr : RowsAt (A k) (E k) (u k) q) (hl : RowsAt (A (k-1)) (E (k-1)) (u (k-1)) q) :
    ‖x k - transformed A E u hM hA hb hi hu x k‖ ≤ q * ‖x‖ := by
  rw [transformed_apply, hnext, hprev]
  rw [hprev] at hl
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨(hr (x k) (x (k+1))).1.trans (mul_le_mul_of_nonneg_left
    (max_le (x.norm_coe_le_norm _) (x.norm_coe_le_norm _)) hq),
    (hl (x (k-1)) 0).2.trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) hq)⟩

theorem RowsAt.mono {A : Op (X × Y)} {E : Frame (X × Y)} {u : Op X} {q q' : ℝ}
    (hr : RowsAt A E u q) (h : q ≤ q') : RowsAt A E u q' := by
  intro x y
  exact ⟨(hr x y).1.trans
    (mul_le_mul_of_nonneg_right h ((norm_nonneg _).trans (le_max_left _ _))),
    (hr x y).2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]

/-- A finite change of basis in the middle introduces no smallness condition. -/
theorem onto_of_rows {A : ℤ → Op (X × Y)} {E : ℤ → Frame (X × Y)} {u : ℤ → Op X}
    {M N C q : ℝ} (hM : 0 ≤ M) (hA : ∀ k, ‖A k‖ ≤ M)
    (hb : ∀ k, ‖(E k).toContinuousLinearMap‖ ≤ C)
    (hi : ∀ k, ‖(E k).symm.toContinuousLinearMap‖ ≤ N)
    (hu : ∀ k, ‖u k‖ < 1 ∧ Injective (u k)) (hq : 0 ≤ q) (hq1 : q < 1)
    (hE : ∀ᶠ k in cofinite, E (k+1) = E k ∧ E (k-1) = E k)
    (hr : ∀ᶠ k in cofinite, RowsAt (A k) (E k) (u k) q)
    (hk : NoKernel A) :
    Surjective (difference A hM hA) := by
  have hshift : Tendsto (fun n : ℤ ↦ n-1) cofinite cofinite :=
    (show Injective (fun n : ℤ ↦ n-1) from fun _ _ he ↦ sub_left_inj.mp he).tendsto_cofinite
  let L := transformed A E u hM hA hb hi hu
  have hL : Injective L :=
    (pre_injective hi hu).comp
      ((difference_injective hM hA hk).comp (basisMap_injective hb))
  have hs : Surjective L := by
    apply onto_of_tail_estimate L hL hq hq1
    filter_upwards [hE, hr, hshift.eventually hr] with k he h₁ h₂
    intro x
    exact transformed_bound hM hA hb hi hu hq x k he.1 he.2 h₁ h₂
  intro b
  obtain ⟨z,hz⟩ := hs (pre E u hi hu b)
  exact ⟨basisMap E hb z, pre_injective hi hu hz⟩


omit [FiniteDimensional ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
/-- A left-inverse identity in the first component makes the reverse
propagator onto and hence injective in finite dimension. -/
private theorem first_injective {T : Op (X × Y)} {E : Frame (X × Y)} {u : Op X} {s : Op Y}
    (hd : ∀ x : X × Y,
      u (E.symm (T (E x))).1 = x.1 ∧ (E.symm (T (E x))).2 = s x.2) :
    Injective u := by
  have hu : Surjective u.toLinearMap := by
    intro x
    exact ⟨(E.symm (T (E (x,0)))).1, (hd (x,0)).1⟩
  exact (LinearMap.injective_iff_surjective (K := ℝ) (V := X) (f := u.toLinearMap)).mpr hu

/-- Use the limiting eigenbases on the two tails, allowing an unrestricted
jump at block zero. In particular there is no uniformity requirement on
the length or norms of the middle blocks. -/
theorem difference_surjective {A : ℤ → Op (X × Y)} {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ n, ‖A n‖ ≤ M)
    (hL : SaddleEnd A atBot) (hR : SaddleEnd A atTop)
    (hk : NoKernel A) :
    Surjective (difference A hM hA) := by
  obtain ⟨T₁,E₁,u₁,s₁,h₁,hu₁,hs₁,hd₁⟩ := hL
  obtain ⟨T₂,E₂,u₂,s₂,h₂,hu₂,hs₂,hd₂⟩ := hR
  obtain ⟨q₁,hq₁,hq₁',hr₁⟩ := eventually_rows h₁ E₁ hu₁ hs₁ hd₁
  obtain ⟨q₂,_,hq₂',hr₂⟩ := eventually_rows h₂ E₂ hu₂ hs₂ hd₂
  let E (k : ℤ) := if k < 0 then E₁ else E₂
  let u (k : ℤ) := if k < 0 then u₁ else u₂
  have hb (k : ℤ) : ‖(E k).toContinuousLinearMap‖ ≤
      max ‖E₁.toContinuousLinearMap‖ ‖E₂.toContinuousLinearMap‖ := by
    unfold E
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hi (k : ℤ) : ‖(E k).symm.toContinuousLinearMap‖ ≤
      max ‖E₁.symm.toContinuousLinearMap‖ ‖E₂.symm.toContinuousLinearMap‖ := by
    unfold E
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hu (k : ℤ) : ‖u k‖ < 1 ∧ Injective (u k) := by
    unfold u
    split
    · exact ⟨hu₁, first_injective hd₁⟩
    · exact ⟨hu₂, first_injective hd₂⟩
  refine onto_of_rows hM hA hb hi hu (hq₁.trans (le_max_left _ _))
    (max_lt hq₁' hq₂') ?_ ?_ hk
  · rw [Int.cofinite_eq, eventually_sup]
    constructor
    · filter_upwards [eventually_lt_atBot (-1 : ℤ)] with k hk'
      simp [E, show k+1 < 0 by omega, show k-1 < 0 by omega, show k < 0 by omega]
    · filter_upwards [eventually_gt_atTop (0 : ℤ)] with k hk'
      simp [E, show ¬ k+1 < 0 by omega, show ¬ k-1 < 0 by omega, show ¬ k < 0 by omega]
  · rw [Int.cofinite_eq, eventually_sup]
    constructor
    · filter_upwards [eventually_lt_atBot (0 : ℤ), hr₁] with k hk' hr
      simpa [E,u,hk'] using hr.mono (le_max_left q₁ q₂)
    · filter_upwards [eventually_ge_atTop (0 : ℤ), hr₂] with k hk' hr
      simpa [E,u,not_lt.mpr hk'] using hr.mono (le_max_right q₁ q₂)

/-- Inverse of the limiting slow difference operator, bundled together with
its linearity, continuity and continuous inverse. -/
theorem bounded_inverse {A : ℤ → Op (X × Y)}
    (hL : SaddleEnd A atBot) (hR : SaddleEnd A atTop)
    (hk : NoKernel A) :
    ∃ G : Paths (X × Y) ≃L[ℝ] Paths (X × Y), ∀ (b : Paths (X × Y)) (k : ℤ),
      G b (k+1) = A k (G b k) + b (k+1) := by
  obtain ⟨M,hM,hA⟩ := bounded_of_ends hL hR
  let D := difference A hM hA
  have hin : Injective D := difference_injective hM hA hk
  have hsur : Surjective D := difference_surjective hM hA hL hR hk
  let U := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hin)
    (LinearMap.range_eq_top.mpr hsur)
  refine ⟨U.symm, ?_⟩
  intro b k
  have hd : difference A hM hA (U.symm b) (k+1) = b (k+1) :=
    congrArg (fun x : Paths (X × Y) ↦ x (k+1)) (U.apply_symm_apply b)
  rw [difference_apply, add_sub_cancel_right, sub_eq_iff_eq_add] at hd
  exact hd.trans (add_comm _ _)


/-! ### Constant end blocks and operator estimates -/

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
/-- A constant hyperbolic end has no bounded homogeneous solution
except zero. Both directions follow by contracting the same sup norm. -/
theorem constant_kernel {T : Op (X × Y)} (E : Frame (X × Y)) {u : Op X} {s : Op Y}
    (hu : ‖u‖ < 1) (hs : ‖s‖ < 1)
    (hd : ∀ x : X × Y,
      u (E.symm (T (E x))).1 = x.1 ∧ (E.symm (T (E x))).2 = s x.2) :
    NoKernel (fun _ ↦ T) := by
  obtain ⟨q,hq,hq1,hrow⟩ := eventually_rows
    (A := fun _ ↦ T) (l := atTop) tendsto_const_nhds E hu hs hd
  obtain ⟨_,hr⟩ := hrow.exists
  intro z hz he
  obtain ⟨C,hC⟩ := hz
  let x : Paths (X × Y) := .ofNormedAddCommGroup (fun k ↦ E.symm (z k))
    continuous_of_discreteTopology (‖E.symm.toContinuousLinearMap‖ * C)
    (fun k ↦ E.symm.toContinuousLinearMap.le_opNorm_of_le (hC k))
  have he' (k : ℤ) : E.symm (T (E (x k))) = x (k+1) := by
    change E.symm (T (E (E.symm (z k)))) = E.symm (z (k+1))
    rw [E.apply_symm_apply, he]
  have hb : ‖x‖ ≤ q * ‖x‖ := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro k
    have h₁ := (hr (x k) (x (k+1))).1
    rw [he', sub_self, map_zero, add_zero] at h₁
    have h₂ := (hr (x (k-1)) 0).2
    rw [he', sub_add_cancel] at h₂
    simp only [Prod.norm_def, max_le_iff]
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_left
      (max_le (x.norm_coe_le_norm _) (x.norm_coe_le_norm _)) hq),
      h₂.trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) hq)⟩
  have hx : x = 0 := by
    by_contra h
    exact (not_lt_of_ge hb) (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) hq1)
  funext k
  apply E.symm.injective
  rw [Pi.zero_apply, map_zero]
  exact show x k = 0 by rw [hx]; rfl

/-- The same theorem applies to the two constant schedules. -/
theorem constant_inverse {T : Op (X × Y)} (E : Frame (X × Y)) {u : Op X} {s : Op Y}
    (hu : ‖u‖ < 1) (hs : ‖s‖ < 1)
    (hd : ∀ x : X × Y,
      u (E.symm (T (E x))).1 = x.1 ∧ (E.symm (T (E x))).2 = s x.2) :
    ∃ G : Paths (X × Y) ≃L[ℝ] Paths (X × Y), ∀ (b : Paths (X × Y)) (k : ℤ),
      G b (k+1) = T (G b k) + b (k+1) :=
  bounded_inverse (A := fun _ ↦ T) ⟨T,E,u,s,tendsto_const_nhds,hu,hs,hd⟩
    ⟨T,E,u,s,tendsto_const_nhds,hu,hs,hd⟩ (constant_kernel E hu hs hd)



section Quantitative

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Transfer an operator on bounded sequences to a uniform estimate for
unbundled solutions, including uniqueness among all bounded solutions. -/
theorem hasInverse_of_equiv {A : ℤ → Op W} (G : Paths W ≃L[ℝ] Paths W)
    (hg : ∀ (b : Paths W) (k : ℤ), G b (k+1) = A k (G b k) + b (k+1))
    {K : ℝ} (hK : ‖G.toContinuousLinearMap‖ ≤ K) :
    Bilateral.HasInverse A (fun _ ↦ 1) K := by
  refine ⟨(norm_nonneg _).trans hK, ?_⟩
  intro y M hy
  simp only [one_mul] at hy
  let b : Paths W := .ofNormedAddCommGroupDiscrete y M hy
  refine ⟨G b, hg b, ?_, ?_⟩
  · intro n
    rw [one_mul]
    have hb : ‖b‖ ≤ M := BoundedContinuousFunction.norm_le_of_nonempty.mpr hy
    exact ((G b).norm_coe_le_norm n).trans
      (G.toContinuousLinearMap.le_of_opNorm_le_of_le hK hb)
  · rintro z hz ⟨C,hC⟩
    simp only [one_mul] at hC
    let w : Paths W := .ofNormedAddCommGroupDiscrete z C hC
    obtain ⟨v,hv⟩ := G.surjective w
    have he : v = b := by
      apply BoundedContinuousFunction.ext
      intro k
      have h := hg v (k-1)
      rw [hv,sub_add_cancel] at h
      have h' := hz (k-1)
      rw [sub_add_cancel] at h'
      exact add_left_cancel (h.symm.trans h')
    rw [← he, hv]
    rfl

end Quantitative

/-- One positive constant suffices for every forcing and every bounded
solution on this sequence of blocks. -/
theorem uniform_inverse {A : ℤ → Op (X × Y)}
    (hl : SaddleEnd A atBot) (hr : SaddleEnd A atTop) (hk : NoKernel A) :
    ∃ K : ℝ, 0 < K ∧ Bilateral.HasInverse A (fun _ ↦ 1) K := by
  obtain ⟨G,hG⟩ := bounded_inverse hl hr hk
  exact ⟨‖G.toContinuousLinearMap‖ + 1, by positivity,
    hasInverse_of_equiv G hG (le_add_of_nonneg_right zero_le_one)⟩

end Kirchhoff.Slow.SplitInverse
