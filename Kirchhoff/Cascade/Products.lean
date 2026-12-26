module

public import Kirchhoff.Cascade.Gap
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Normalized products on passive half-stays

The transfer at the earliest time acts first and therefore occurs on the right.
A bound on all reference subproducts controls perturbations by their total norm.
This also controls every tail of a product approaching an elliptic or a signed
normalized hyperbolic return.
-/

noncomputable section

namespace Kirchhoff.Cascade.Products

open Finset Filter
open scoped Topology

section Algebra

variable {R : Type*} [Monoid R]

/-- Transfer starting at index `r` over `n` steps. -/
def segment (A : ℕ → R) (r : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => A (r + n) * segment A r n

@[simp] theorem segment_zero (A : ℕ → R) (r : ℕ) : segment A r 0 = 1 := rfl

theorem segment_succ (A : ℕ → R) (r n : ℕ) :
    segment A r (n+1) = A (r+n) * segment A r n := rfl

theorem segment_add (A : ℕ → R) (r n m : ℕ) :
    segment A r (n + m) = segment A (r + n) m * segment A r n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, segment_succ, ih, segment_succ A (r+n) m,
      Nat.add_assoc r n m, mul_assoc]

theorem segment_succ_left (A : ℕ → R) (r n : ℕ) :
    segment A r (n+1) = segment A (r+1) n * A r := by
  rw [Nat.add_comm, segment_add, segment_succ, segment_zero, mul_one, Nat.add_zero r]

@[simp] theorem segment_const (U : R) (r n : ℕ) :
    segment (fun _ => U) r n = U ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [segment_succ, ih, pow_succ']

theorem segment_unit {A : ℕ → R} (h : ∀ i, IsUnit (A i)) (r n : ℕ) :
    IsUnit (segment A r n) := by
  induction n with
  | zero => exact isUnit_one
  | succ n ih => exact (h (r+n)).mul ih

end Algebra

section Perturbation

variable {R : Type*} [NormedRing R]

/-- Exact variation of constants, with the perturbed transfer on the right. -/
theorem segment_sub (A B : ℕ → R) (r n : ℕ) :
    segment B r n - segment A r n =
    ∑ j ∈ range n, segment A (r+j+1) (n-(j+1)) * (B (r+j) - A (r+j)) * segment B r j := by
  let F : ℕ → R := fun j => segment A (r+j) (n-j) * segment B r j
  have h : F n - F 0 = segment B r n - segment A r n := by simp [F]
  rw [← h, ← sum_range_sub]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  dsimp [F]
  rw [show n-j = n-(j+1)+1 by omega, segment_succ_left A, segment_succ B,
    ← Nat.add_assoc r j 1, mul_sub, sub_mul, ← mul_assoc]

private theorem exp_step (K x e : ℝ) (hK : 0 ≤ K) :
    K * e * (K * Real.exp (K * x)) ≤
      K * Real.exp (K * (x+e)) - K * Real.exp (K*x) := by
  rw [mul_add K x, Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (K * e))
    (show 0 ≤ K * Real.exp (K*x) by positivity)
  linarith

/-- No individual perturbed inverse or long unnormalized product appears here. -/
theorem perturbation {A : ℕ → R} (B : ℕ → R) (r n : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ i j, r ≤ i → i+j ≤ r+n → ‖segment A i j‖ ≤ K) :
    ‖segment B r n - segment A r n‖ ≤
      K * (Real.exp (K * ∑ j ∈ range n, ‖B (r+j) - A (r+j)‖) - 1) := by
  let e : ℕ → ℝ := fun j => ‖B (r+j) - A (r+j)‖
  let F : ℕ → ℝ := fun j => K * Real.exp (K * ∑ k ∈ range j, e k)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hF : F n - F 0 = K * (Real.exp (K * ∑ j ∈ range n, ‖B (r+j) - A (r+j)‖) - 1) := by
      simp [F, e, mul_sub]
    rw [← hF, ← sum_range_sub, segment_sub]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j hj
    have hj' := mem_range.mp hj
    have hb : ‖segment B r j‖ ≤ F j := by
      refine (norm_le_norm_sub_add (a := segment B r j) (b := segment A r j)).trans ?_
      apply (add_le_add (ih j hj' (fun i l h₁ h₂ => hA i l h₁ (by omega)))
        (hA r j le_rfl (by omega))).trans
      simp [F, e, mul_sub]
    have ha : ‖segment A (r+j+1) (n-(j+1))‖ ≤ K :=
      hA _ _ (by omega) (by omega)
    refine (norm_mul_le _ _).trans ?_
    apply (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) hb (norm_nonneg _)
      (mul_nonneg hK (norm_nonneg _))).trans
    dsimp [F, e]
    rw [sum_range_succ]
    exact exp_step _ _ _ hK

theorem perturbation_le {A B : ℕ → R} {r n : ℕ} {K ξ : ℝ} (hK : 0 ≤ K)
    (hA : ∀ i j, r ≤ i → i+j ≤ r+n → ‖segment A i j‖ ≤ K)
    (hξ : ∑ j ∈ range n, ‖B (r+j) - A (r+j)‖ ≤ ξ) :
    ‖segment B r n - segment A r n‖ ≤ K * (Real.exp (K * ξ) - 1) := by
  exact (perturbation B r n hK hA).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ hK)) le_rfl) hK)

end Perturbation

section Geometric

variable {R : Type*} [NormedRing R]

private theorem geom_subsum {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ range n, q^j ≤ 1 / (1-q) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-q)]
  have h := geom_sum_mul q n
  linarith [pow_nonneg hq n]

/-- The sum of all errors on any tail, independently of the length of the tail. -/
theorem geometric_total {A : ℕ → R} {U : R} {C q : ℝ}
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ j, ‖A j - U‖ ≤ C * q^j) (r n : ℕ) :
    ∑ j ∈ range n, ‖A (r+j) - U‖ ≤ (C / (1-q)) * q^r := by
  calc
    _ ≤ ∑ j ∈ range n, C * q^r * q^j := sum_le_sum fun j _ => by
      simpa only [pow_add, mul_assoc] using h (r+j)
    _ = C * q^r * ∑ j ∈ range n, q^j := (mul_sum _ _ _).symm
    _ ≤ C * q^r * (1 / (1-q)) := mul_le_mul_of_nonneg_left
      (geom_subsum hq hq1 n) (by positivity)
    _ = _ := by ring

private theorem exp_sub_one_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp x - 1 ≤ Real.exp y * x := by
  have ha := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg x)
    (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxy) hx)
  linarith

/-- Direct estimate against the limiting power on any interval in a half-stay.
Here `K` controls the powers of the limiting transfer in the original norm. -/
theorem replace_tail {A : ℕ → R} {U : R} {K C q : ℝ} (hK : 0 ≤ K)
    (hU : ∀ n : ℕ, ‖U^n‖ ≤ K)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ j, ‖A j - U‖ ≤ C * q^j) (r n : ℕ) :
    ‖segment A r n - U^n‖ ≤
      (K * Real.exp (K * (C / (1-q))) * (K * (C / (1-q)))) * q^r := by
  have ht := perturbation_le (A := fun _ => U) hK
    (fun i j _ _ => by simpa using hU j) (geometric_total hC hq hq1 h r n)
  rw [segment_const] at ht
  have hq0 : 0 < 1 - q := by linarith
  have hl : K * (C / (1-q) * q^r) ≤ K * (C / (1-q)) := by
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hq hq1.le)) hK
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left (exp_sub_one_le (by positivity) hl) hK).trans
  exact le_of_eq (by ring)

/-- The same bound works uniformly over the family of parameters. -/
theorem geometric_uniform_products {X : Type*} {A : X → ℕ → R} {U : X → R}
    {K C q : ℝ} (hK : 0 ≤ K)
    (hU : ∀ x, ∀ n : ℕ, ‖U x ^ n‖ ≤ K)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ x j, ‖A x j - U x‖ ≤ C * q^j) :
    ∃ D : ℝ, 0 ≤ D ∧ (∀ x r n, ‖segment (A x) r n‖ ≤ D) ∧
      ∀ x r n, ‖segment (A x) r n - U x ^ n‖ ≤ D * q^r := by
  let M := K * Real.exp (K * (C / (1-q))) * (K * (C / (1-q)))
  have hq0 : 0 < 1-q := by linarith
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M + K, add_nonneg hM hK, ?_, ?_⟩
  · intro x r n
    refine (norm_le_norm_sub_add _ (U x ^ n)).trans (add_le_add ?_ (hU x n))
    exact (replace_tail hK (hU x) hC hq hq1 (h x) r n).trans
      (mul_le_of_le_one_right hM (pow_le_one₀ hq hq1.le))
  · intro x r n
    exact (replace_tail hK (hU x) hC hq hq1 (h x) r n).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (pow_nonneg hq r))

/-- A single uniform constant bounds the normalized subproducts and replacement error. -/
theorem geometric_products {A : ℕ → R} {U : R} {K C q : ℝ} (hK : 0 ≤ K)
    (hU : ∀ n : ℕ, ‖U^n‖ ≤ K)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ j, ‖A j - U‖ ≤ C * q^j) :
    ∃ D : ℝ, 0 ≤ D ∧ (∀ r n, ‖segment A r n‖ ≤ D) ∧
      ∀ r n, ‖segment A r n - U^n‖ ≤ D * q^r := by
  obtain ⟨D, hD, hb, he⟩ := geometric_uniform_products
    (A := fun _ : Unit => A) (U := fun _ => U) hK (fun _ => hU) hC hq hq1 (fun _ => h)
  exact ⟨D, hD, hb (), he ()⟩

/-- Replace the last `m` returns following a prefix of length `n`. -/
theorem replace_after {A : ℕ → R} {U : R} {D q : ℝ}
    (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hb : ∀ r n, ‖segment A r n‖ ≤ D)
    (he : ∀ r n, ‖segment A r n - U^n‖ ≤ D * q^r) (r n m : ℕ) :
    ‖segment A r (n+m) - U^m * segment A r n‖ ≤ D^2 * q^(r+n) := by
  rw [segment_add, ← sub_mul]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul (he (r+n) m) (hb r n) (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

end Geometric

section Limits

variable {R : Type*} [NormedRing R] [CompleteSpace R]

/-- The initial `n` returns determine a model for all later products. For each
fixed `n`, the model has a limit in the remaining length. The errors vanish
uniformly as `n` increases. -/
private theorem limit_by_replacement {S : ℕ → R} {b : ℕ → ℝ}
    {model : ℕ → ℕ → R} {a : ℕ → R}
    (hb : Tendsto b atTop (𝓝 0))
    (hm : ∀ n, Tendsto (model n) atTop (𝓝 (a n)))
    (he : ∀ n m, ‖S (n+m) - model n m‖ ≤ b n) :
    ∃ L : R, Tendsto S atTop (𝓝 L) ∧ ∀ n, ‖L - a n‖ ≤ b n := by
  have hc : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by linarith))).exists
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hm n) (ε/4) (by linarith)
    have close (i : ℕ) (hi : n + M ≤ i) : dist (S i) (a n) < ε/2 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
      refine (dist_triangle _ (model n m) _).trans_lt ?_
      have h := he n m
      rw [← dist_eq_norm] at h
      have h' := hM m (by omega)
      linarith
    refine ⟨n+M, fun i hi j hj => (dist_triangle _ (a n) _).trans_lt ?_⟩
    rw [dist_comm (a n)]
    linarith [close i hi, close j hj]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, fun n => ?_⟩
  have h' : Tendsto (fun m => S (n+m)) atTop (𝓝 L) := by
    simpa only [Nat.add_comm n] using (tendsto_add_atTop_iff_nat n).mpr hL
  exact le_of_tendsto' (h'.sub (hm n)).norm (he n)

private theorem scaled_geometric_limit {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (C : ℝ) (r : ℕ) : Tendsto (fun n : ℕ => C * q^(r+n)) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul (C*q^r)
  simpa only [pow_add, ← mul_assoc, mul_zero] using ht

/-- On an elliptic half-stay, remove the bounded power at the marked end. -/
theorem elliptic_limit {A : ℕ → R} {U V : R} {K D q : ℝ}
    (hvu : V * U = 1) (hV : ∀ n : ℕ, ‖V^n‖ ≤ K)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hq : 0 ≤ q) (hq1 : q < 1)
    (hb : ∀ r n, ‖segment A r n‖ ≤ D)
    (he : ∀ r n, ‖segment A r n - U^n‖ ≤ D * q^r) (r : ℕ) :
    ∃ L : R, Tendsto (fun n => V^n * segment A r n) atTop (𝓝 L) ∧
      ∀ n, ‖L - V^n * segment A r n‖ ≤ K * D^2 * q^(r+n) := by
  apply limit_by_replacement (model := fun n _ => V^n * segment A r n)
    (scaled_geometric_limit hq hq1 _ r) (fun _ => tendsto_const_nhds)
  intro n m
  have heq : V^n * segment A r n =
      V^(n+m) * (U^m * segment A r n) := by
    rw [pow_add, mul_assoc, ← mul_assoc (V^m), pow_mul_pow_eq_one m hvu, one_mul]
  rw [heq, ← mul_sub, mul_assoc K]
  exact (norm_mul_le _ _).trans (mul_le_mul (hV _) (replace_after hD hq hb he r n m)
    (norm_nonneg _) hK)

/-- A right-handed or left-handed product is treated by choosing the time
orientation of the half-stay. For the displayed orientation the prefactor
is on the left. Invertibility of the limit follows by starting far out,
where the factored limit is close to the identity. -/
theorem elliptic_products {A : ℕ → R} {U V : R} {K C q : ℝ}
    (huv : U * V = 1) (hvu : V * U = 1)
    (hK : 0 ≤ K) (hU : ∀ n : ℕ, ‖U^n‖ ≤ K) (hV : ∀ n : ℕ, ‖V^n‖ ≤ K)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ j, ‖A j - U‖ ≤ C * q^j) (hA : ∀ i, IsUnit (A i)) :
    ∃ L : R, IsUnit L ∧ Tendsto (fun n => V^n * segment A 0 n) atTop (𝓝 L) ∧
      Tendsto (fun n => segment A 0 n - U^n * L) atTop (𝓝 0) := by
  obtain ⟨D, hD, hb, he⟩ := geometric_products hK hU hC hq hq1 h
  choose L hL hdist using elliptic_limit hvu hV hK hD hq hq1 hb he
  refine ⟨L 0, ?_, hL 0, ?_⟩
  · obtain ⟨r, hr⟩ := ((scaled_geometric_limit hq hq1 (K * D^2) 0).eventually
      (gt_mem_nhds zero_lt_one)).exists
    have h' : ‖1 - L r‖ < 1 := by
      rw [norm_sub_rev]
      apply lt_of_le_of_lt _ (show K * D^2 * q^(0+r) < 1 from hr)
      simpa using hdist r 0
    have hur : IsUnit (L r) := by simpa using isUnit_one_sub_of_norm_lt_one h'
    have huv' : IsUnit V := ⟨⟨V, U, hvu, huv⟩, rfl⟩
    have eq : L 0 = V^r * L r * segment A 0 r := by
      have ht := (tendsto_add_atTop_iff_nat r).mpr (hL 0)
      apply tendsto_nhds_unique ht
      apply (((hL r).const_mul (V^r)).mul_const (segment A 0 r)).congr'
      refine Eventually.of_forall fun n => ?_
      dsimp
      rw [Nat.add_comm n r, segment_add, Nat.zero_add, pow_add]
      simp only [mul_assoc]
    rw [eq]
    exact ((huv'.pow r).mul hur).mul (segment_unit hA 0 r)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (hL 0)).const_mul K
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => norm_nonneg _)
    intro n
    have eq : segment A 0 n - U^n * L 0 =
        U^n * (V^n * segment A 0 n - L 0) := by
      rw [mul_sub, ← mul_assoc, pow_mul_pow_eq_one n huv, one_mul]
    dsimp only
    rw [eq]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hU n) (norm_nonneg _))

end Limits

section Hyperbolic

variable {R : Type*} [NormedRing R]

/-- The signed normal form of a normalized hyperbolic power. -/
theorem split_power [NormedAlgebra ℝ R] {P : R} (hp : P * P = P) (d : ℝ) (n : ℕ) :
    (P + d • (1-P))^n = P + d^n • (1-P) := by
  have hps : P * (1-P) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have hsp : (1-P) * P = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have hss : (1-P) * (1-P) = 1-P := by rw [mul_sub, mul_one, hsp, sub_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add, hp, mul_smul_comm, hps, smul_zero,
      smul_mul_assoc, hsp, smul_zero, smul_mul_assoc, mul_smul_comm, hss, smul_smul,
      pow_succ, add_zero, zero_add]

theorem split_bound [NormedAlgebra ℝ R] {P U : R} {d : ℝ}
    (hp : P * P = P) (hd : 0 ≤ d) (hd1 : d < 1)
    (hu : U = P + d • (1-P)) (n : ℕ) :
    ‖U^n‖ ≤ ‖P‖ + ‖1-P‖ := by
  rw [hu, split_power hp]
  apply (norm_add_le _ _).trans
  exact add_le_add le_rfl (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hd n)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hd hd1.le))

theorem split_tendsto [NormedAlgebra ℝ R] {P U : R} {d : ℝ}
    (hp : P * P = P) (hd : 0 ≤ d) (hd1 : d < 1)
    (hu : U = P + d • (1-P)) : Tendsto (fun n : ℕ => U^n) atTop (𝓝 P) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd1).smul
    (tendsto_const_nhds (x := 1-P))
  simpa only [hu, split_power hp, zero_smul, add_zero] using
    (tendsto_const_nhds (x := P)).add ht

/-- Replacement at an intermediate mark, with the transient stable component
and the accumulated tail error both explicit. -/
theorem hyperbolic_replacement [NormedAlgebra ℝ R]
    {A : ℕ → R} {P U : R} {D q d : ℝ}
    (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hb : ∀ r n, ‖segment A r n‖ ≤ D)
    (he : ∀ r n, ‖segment A r n - U^n‖ ≤ D * q^r)
    (hp : P * P = P) (hd : 0 ≤ d)
    (hu : U = P + d • (1-P)) (r n m : ℕ) :
    ‖segment A r (n+m) - P * segment A r n‖ ≤
      D^2 * q^(r+n) + d^m * ‖1-P‖ * D := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (U^m * segment A r n) _).trans
  apply add_le_add (replace_after hD hq hb he r n m)
  rw [← sub_mul, hu, split_power hp, add_sub_cancel_left]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hd m)]
  exact mul_le_mul_of_nonneg_left (hb r n) (by positivity)

variable [CompleteSpace R]

/-- Simultaneous tail limits, in the original norm. Their images belong to the
limiting unstable space. The product up to a cut transports the corresponding
kernels exactly. -/
theorem projected_limits {A : ℕ → R} {P U : R} {D q : ℝ}
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hq1 : q < 1)
    (hb : ∀ r n, ‖segment A r n‖ ≤ D)
    (he : ∀ r n, ‖segment A r n - U^n‖ ≤ D * q^r)
    (hp : Tendsto (fun n : ℕ => U^n) atTop (𝓝 P)) :
    ∃ L : ℕ → R, (∀ r, Tendsto (segment A r) atTop (𝓝 (L r))) ∧
      (∀ r, ‖L r - P‖ ≤ D * q^r) ∧ (∀ r, P * L r = L r) ∧
      (∀ r n, L (r+n) * segment A r n = L r) := by
  have hex (r : ℕ) : ∃ L : R, Tendsto (segment A r) atTop (𝓝 L) ∧
      ∀ n, ‖L - P * segment A r n‖ ≤ D^2 * q^(r+n) := by
    apply limit_by_replacement (model := fun n m => U^m * segment A r n)
      (scaled_geometric_limit hq hq1 _ r) (fun n => hp.mul_const (segment A r n))
    exact replace_after hD hq hb he r
  choose L hL hlim using hex
  refine ⟨L, hL, fun r => le_of_tendsto' ((hL r).sub hp).norm (he r), ?_, ?_⟩
  · intro r
    have ht : Tendsto (fun n => P * segment A r n) atTop (𝓝 (L r)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (scaled_geometric_limit hq hq1 (D^2) r) (fun _ => norm_nonneg _)
        (fun n => by dsimp only; rw [norm_sub_rev]; exact hlim r n)
    exact tendsto_nhds_unique ((hL r).const_mul P) ht
  · intro r n
    have ht := (tendsto_add_atTop_iff_nat n).mpr (hL r)
    apply tendsto_nhds_unique _ ht
    exact ((hL (r+n)).mul_const (segment A r n)).congr'
      (Eventually.of_forall fun m => by dsimp; rw [Nat.add_comm m n, segment_add])

/-- The unstable projection survives the perturbation at every cut. -/
theorem hyperbolic_products [NormedAlgebra ℝ R] {A : ℕ → R} {P U : R} {C q d : ℝ}
    (hp : P * P = P) (hp0 : P ≠ 0) (hd : 0 ≤ d) (hd1 : d < 1)
    (hu : U = P + d • (1-P))
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ j, ‖A j - U‖ ≤ C * q^j) (hA : ∀ i, IsUnit (A i)) :
    ∃ (D : ℝ) (L : ℕ → R), 0 ≤ D ∧
      (∀ r n, ‖segment A r n‖ ≤ D) ∧ (∀ r, Tendsto (segment A r) atTop (𝓝 (L r))) ∧
      (∀ r, ‖L r - P‖ ≤ D * q^r) ∧ (∀ r, P * L r = L r) ∧
      (∀ r n, L (r+n) * segment A r n = L r) ∧ (∀ r, L r ≠ 0) := by
  obtain ⟨D, hD, hb, he⟩ := geometric_products (by positivity) (split_bound hp hd hd1 hu)
    hC hq hq1 h
  obtain ⟨L, hL, hnear, him, hcut⟩ := projected_limits hD hq hq1 hb he
    (split_tendsto hp hd hd1 hu)
  refine ⟨D, L, hD, hb, hL, hnear, him, hcut, ?_⟩
  intro r hr
  obtain ⟨n, hn⟩ := ((scaled_geometric_limit hq hq1 D r).eventually
    (gt_mem_nhds (norm_pos_iff.mpr hp0))).exists
  have hz : L (r+n) = 0 :=
    (segment_unit hA r n).mul_right_cancel (by rw [hcut, hr, zero_mul])
  have hh := (hnear (r+n)).trans_lt (show D * q^(r+n) < ‖P‖ from hn)
  simp [hz] at hh

end Hyperbolic

section Plane

open Module Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "EndR" => E →L[ℝ] E

theorem unit_of_det_ne_zero {T : EndR} (h : T.det ≠ 0) : IsUnit T := by
  have h' : IsUnit T.toLinearMap := (LinearMap.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr h)
  obtain ⟨W, hw⟩ := h'
  refine ⟨⟨T, LinearMap.toContinuousLinearMap (↑(W⁻¹) : E →ₗ[ℝ] E), ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun (show T.toLinearMap * (↑(W⁻¹) : E →ₗ[ℝ] E) = 1 by
      rw [← hw]; exact W.mul_inv) x
  · apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun (show (↑(W⁻¹) : E →ₗ[ℝ] E) * T.toLinearMap = 1 by
      rw [← hw]; exact W.inv_mul) x

omit [FiniteDimensional ℝ E] in
theorem segment_det_one {A : ℕ → EndR} (ha : ∀ n, (A n).det = 1) (r n : ℕ) :
    (segment A r n).det = 1 := by
  induction n with
  | zero =>
    change LinearMap.det ((1 : EndR).toLinearMap) = 1
    rw [ContinuousLinearMap.toLinearMap_one, map_one]
  | succ n ih =>
    have h : LinearMap.det (A (r+n)).toLinearMap = 1 := ha _
    change LinearMap.det (segment A r n).toLinearMap = 1 at ih
    rw [segment_succ]
    change LinearMap.det (A (r+n) * segment A r n).toLinearMap = 1
    rw [ContinuousLinearMap.toLinearMap_mul, map_mul, h, ih, one_mul]

/-- The fixed elliptic factor has determinant one. -/
theorem elliptic_half {A : ℕ → EndR} {U : EndR} {C q : ℝ}
    (hE : finrank ℝ E = 2) (hU : Elliptic.Hyp U)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ j, ‖A j - U‖ ≤ C * q^j) (hA : ∀ i, (A i).det = 1) :
    ∃ L : EndR, L.det = 1 ∧ IsUnit L ∧
      Tendsto (fun n => (Elliptic.backward U)^n * segment A 0 n) atTop (𝓝 L) ∧
      Tendsto (fun n => segment A 0 n - U^n * L) atTop (𝓝 0) := by
  obtain ⟨L, hu, ht, hs⟩ := elliptic_products (hU.mul_backward hE) (hU.backward_mul hE)
    (by positivity) (hU.norm_pow_le hE) (hU.norm_backward_pow_le hE) hC hq hq1 h
    (fun i => unit_of_det_ne_zero (by rw [hA]; exact one_ne_zero))
  refine ⟨L, ?_, hu, ht, hs⟩
  have hd (n : ℕ) : ((Elliptic.backward U)^n * segment A 0 n).det = 1 := by
    have h': LinearMap.det (segment A 0 n).toLinearMap = 1 := segment_det_one hA 0 n
    have hu' : LinearMap.det U.toLinearMap = 1 := hU.det
    have hpow : LinearMap.det ((U^n).toLinearMap) = 1 := by
      change LinearMap.det (ContinuousLinearMap.toLinearMapRingHom (U^n)) = 1
      rw [map_pow, map_pow]
      change LinearMap.det U.toLinearMap ^ n = 1
      rw [hu', one_pow]
    have hmul := congrArg (fun T : EndR => LinearMap.det T.toLinearMap)
      (pow_mul_pow_eq_one n (hU.mul_backward hE))
    rw [ContinuousLinearMap.toLinearMap_mul, map_mul, hpow, one_mul,
      ContinuousLinearMap.toLinearMap_one, map_one] at hmul
    change LinearMap.det ((Elliptic.backward U)^n * segment A 0 n).toLinearMap = 1
    rw [ContinuousLinearMap.toLinearMap_mul, map_mul, hmul, h', one_mul]
  exact tendsto_nhds_unique_of_eventuallyEq
    (ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp ht)
    tendsto_const_nhds (Eventually.of_forall hd)

/-- The expanding root carries the sign of the trace. -/
theorem expanding_root {t : ℝ} (ht : 2 < |t|) :
    ∃ b : ℝ, 1 < |b| ∧ b + b⁻¹ = t := by
  have h : 0 ≤ t^2 - 4 := by
    nlinarith [sq_abs t]
  have hx := Real.sq_sqrt h
  have hp := Real.sqrt_nonneg (t^2 - 4)
  rcases lt_abs.mp ht with ht' | ht'
  · refine ⟨(t + √(t^2-4)) / 2, by linarith [le_abs_self ((t + √(t^2-4))/2)], ?_⟩
    have hm : ((t - √(t^2-4)) / 2) * ((t + √(t^2-4)) / 2) = 1 := by nlinarith
    rw [← eq_inv_of_mul_eq_one_left hm]
    ring
  · refine ⟨(t - √(t^2-4)) / 2, by linarith [neg_le_abs ((t - √(t^2-4))/2)], ?_⟩
    have hm : ((t + √(t^2-4)) / 2) * ((t - √(t^2-4)) / 2) = 1 := by nlinarith
    rw [← eq_inv_of_mul_eq_one_left hm]
    ring

theorem cayley {U : EndR} (hE : finrank ℝ E = 2) (hU : U.det = 1) :
    U * U - Elliptic.tr U • U + (1 : EndR) = 0 := by
  have hcard := (finrank_eq_card_chooseBasisIndex ℝ E).symm.trans hE
  have hch := LinearMap.aeval_self_charpoly U.toLinearMap
  change LinearMap.det U.toLinearMap = 1 at hU
  rw [LinearMap.charpoly_def, Matrix.charpoly_of_card_eq_two _ hcard,
    ← LinearMap.trace_eq_matrix_trace, LinearMap.det_toMatrix, hU,
    map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, C_1, map_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sq] at hch
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hch x

theorem root_ne_zero {b : ℝ} (hb : 1 < |b|) : b ≠ 0 := by
  intro h
  norm_num [h] at hb

theorem root_small {b : ℝ} (hb : 1 < |b|) : |b⁻¹| < 1 := by
  rw [abs_inv]
  exact inv_lt_one_of_one_lt₀ hb

theorem root_small_sq {b : ℝ} (hb : 1 < |b|) : (b⁻¹)^2 < 1 := by
  rw [← sq_abs]
  exact pow_lt_one₀ (abs_nonneg _) (root_small hb) (by decide)

/-- The expanding projector of a determinant-one hyperbolic period. -/
def expanding (U : EndR) (b : ℝ) : EndR := (b - b⁻¹)⁻¹ • (U - b⁻¹ • 1)

theorem expanding_properties {U : EndR} {b : ℝ}
    (hE : finrank ℝ E = 2) (hU : U.det = 1)
    (hb : 1 < |b|) (ht : b + b⁻¹ = Elliptic.tr U) :
    expanding U b * expanding U b = expanding U b ∧
    expanding U b ≠ 0 ∧ expanding U b ≠ 1 ∧
    b⁻¹ • U = expanding U b + (b⁻¹)^2 • (1 - expanding U b) := by
  have hb0 := root_ne_zero hb
  have hd : b - b⁻¹ ≠ 0 := sub_ne_zero.mpr fun h =>
    (ne_of_gt (lt_trans (root_small hb) hb)) (congrArg abs h)
  have htr : Elliptic.tr (expanding U b) = 1 := by
    simp only [Elliptic.tr, expanding, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one,
      map_smul, map_sub, LinearMap.trace_one, hE, smul_eq_mul]
    change (b - b⁻¹)⁻¹ * (Elliptic.tr U - b⁻¹ * (↑(2:ℕ) : ℝ)) = 1
    rw [← ht]
    push_cast
    convert inv_mul_cancel₀ hd using 2
    ring
  have hbase : U = b⁻¹ • (1 : EndR) + (b - b⁻¹) • expanding U b := by
    rw [expanding, smul_inv_smul₀ hd, add_sub_cancel]
  have hcoeff : b⁻¹ * (b - b⁻¹) = 1 - b⁻¹ * b⁻¹ := by
    rw [mul_sub, inv_mul_cancel₀ hb0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hq : U * U = (b + b⁻¹) • U - (1 : EndR) := by
      have hc := cayley hE hU
      rw [← ht] at hc
      exact sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left hc) |>.trans (by abel)
    have hn : (U - b⁻¹ • (1 : EndR)) * (U - b⁻¹ • (1 : EndR)) =
        (b-b⁻¹) • (U - b⁻¹ • (1 : EndR)) := by
      rw [sub_mul, mul_sub, mul_sub, hq, mul_smul_comm, mul_one, smul_mul_assoc,
        one_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul (b-b⁻¹) b⁻¹, mul_comm (b-b⁻¹),
        hcoeff]
      module
    rw [expanding, smul_mul_assoc, mul_smul_comm, hn, inv_smul_smul₀ hd]
  · intro h0
    rw [h0] at htr
    simp [Elliptic.tr] at htr
  · intro h1
    rw [h1] at htr
    simp [Elliptic.tr, LinearMap.trace_one, hE] at htr
  · calc
      _ = b⁻¹ • (b⁻¹ • (1 : EndR) + (b-b⁻¹) • expanding U b) :=
        congrArg (b⁻¹ • ·) hbase
      _ = _ := by rw [smul_add, smul_smul, smul_smul, hcoeff]; module

/-- A nonzero map fixed by the proper projection has exactly its range. -/
theorem rank_one {P L : EndR} (hE : finrank ℝ E = 2)
    (hp : P * P = P) (hp1 : P ≠ 1) (hl : L ≠ 0) (him : P * L = L) :
    LinearMap.range L.toLinearMap = LinearMap.range P.toLinearMap ∧
      finrank ℝ (LinearMap.range L.toLinearMap) = 1 ∧
      finrank ℝ (LinearMap.ker L.toLinearMap) = 1 := by
  have hbot : LinearMap.range L.toLinearMap ≠ ⊥ := by
    intro h
    apply hl
    exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun (LinearMap.range_eq_bot.mp h) x
  have htop : LinearMap.range P.toLinearMap ≠ ⊤ := by
    intro h
    apply hp1
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp h x
    rw [← hy]
    exact DFunLike.congr_fun hp y
  have hle : LinearMap.range L.toLinearMap ≤ LinearMap.range P.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨L x, DFunLike.congr_fun him x⟩
  have hlb := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hbot)
  rw [finrank_bot] at hlb
  have hub := Submodule.finrank_lt htop
  rw [hE] at hub
  have hmono := Submodule.finrank_mono hle
  have hdim := L.toLinearMap.finrank_range_add_finrank_ker
  rw [hE] at hdim
  exact ⟨Submodule.eq_of_le_of_finrank_eq hle (by omega), by omega, by omega⟩

end Plane

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "EndR" => E →L[ℝ] E

theorem segment_smul (c : ℝ) (A : ℕ → EndR) (r n : ℕ) :
    segment (fun i => c • A i) r n = c^n • segment A r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [segment_succ, segment_succ A, ih, smul_mul_assoc, mul_smul_comm,
      smul_smul, pow_succ']

omit [NormedSpace ℝ E] in
private theorem exponential_of_eventual {z : ℕ → E} {θ : ℝ}
    (hθ : 0 < θ) (h : ∀ᶠ n : ℕ in atTop, ‖z (n+1)‖ ≤ θ * ‖z n‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖z n‖ ≤ C * θ^n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let C := ∑ i ∈ range (N+1), ‖z i‖ / θ^i
  have bound (n : ℕ) (hn : n ≤ N) : ‖z n‖ ≤ C * θ^n := by
    rw [← div_le_iff₀ (pow_pos hθ n)]
    exact single_le_sum (f := fun i => ‖z i‖ / θ^i)
      (fun i _ => by positivity) (mem_range.mpr (by omega : n < N+1))
  refine ⟨C, sum_nonneg (fun i _ => by positivity), ?_⟩
  intro n
  induction n with
  | zero => exact bound 0 (Nat.zero_le _)
  | succ n ih =>
    rcases le_or_gt N n with hn | hn
    · exact (hN n hn).trans ((mul_le_mul_of_nonneg_left ih hθ.le).trans
        (le_of_eq (by ring)))
    · exact bound _ hn

/-- A vector killed by the limit at the current cut has a small expanding
component there. This estimate is for the physical, unnormalized transfer. -/
private theorem kernel_step {A U P L : EndR} {b : ℝ} {w : E}
    (hU : U = b⁻¹ • (1 : EndR) + (b-b⁻¹) • P)
    (hL : L w = 0) :
    ‖A w‖ ≤ (‖A - U‖ + |b⁻¹| + |b-b⁻¹| * ‖L-P‖) * ‖w‖ := by
  have hp : ‖P w‖ ≤ ‖L-P‖ * ‖w‖ := by
    have ht := (L-P).le_opNorm w
    change ‖L w - P w‖ ≤ _ at ht
    simpa [hL] using ht
  have hu : U w = b⁻¹ • w + (b-b⁻¹) • P w := by rw [hU]; rfl
  calc
    _ ≤ ‖A w - U w‖ + ‖U w‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖A-U‖ * ‖w‖ + (‖b⁻¹ • w‖ + ‖(b-b⁻¹) • P w‖) := by
      refine add_le_add ((A-U).le_opNorm w) ?_
      rw [hu]
      exact norm_add_le _ _
    _ ≤ ‖A-U‖ * ‖w‖ + (|b⁻¹| * ‖w‖ + |b-b⁻¹| * (‖L-P‖ * ‖w‖)) := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (abs_nonneg _)))
    _ = _ := by ring

/-- The stable direction can be read from the limits themselves. In particular
no independent existence theorem for a nonautonomous stable graph is needed. -/
theorem decay_of_kernel {A L : ℕ → EndR} {P U : EndR} {b C D q : ℝ}
    (hb : 1 < |b|) (hq : 0 ≤ q) (hq1 : q < 1)
    (hU : U = b⁻¹ • (1 : EndR) + (b-b⁻¹) • P)
    (h : ∀ j, ‖A j - U‖ ≤ C * q^j)
    (hnear : ∀ j, ‖L j - P‖ ≤ D * q^j)
    (hcut : ∀ n, L n * segment (fun j => b⁻¹ • A j) 0 n = L 0)
    {v : E} (hv : L 0 v = 0) :
    ∃ M θ : ℝ, 0 ≤ M ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ n : ℕ, ‖segment A 0 n v‖ ≤ M * θ^n := by
  let z : ℕ → E := fun n => segment A 0 n v
  have hker (n : ℕ) : L n (z n) = 0 := by
    have hs : L n (segment (fun j => b⁻¹ • A j) 0 n v) = 0 :=
      (DFunLike.congr_fun (hcut n) v).trans hv
    rw [segment_smul] at hs
    change L n ((b⁻¹)^n • z n) = 0 at hs
    rw [map_smul] at hs
    exact (smul_eq_zero.mp hs).resolve_left
      (pow_ne_zero n (inv_ne_zero (root_ne_zero hb)))
  obtain ⟨θ, hlt, hθ1⟩ := exists_between (root_small hb)
  have hθ : 0 < θ := (abs_nonneg _).trans_lt hlt
  have ht : Tendsto (fun n : ℕ => C * q^n + |b⁻¹| + |b-b⁻¹| * (D * q^n))
      atTop (𝓝 |b⁻¹|) := by
    have htq := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1
    simpa using ((htq.const_mul C).add_const |b⁻¹|).add ((htq.const_mul D).const_mul |b-b⁻¹|)
  have hc : ∀ᶠ n : ℕ in atTop, ‖z (n+1)‖ ≤ θ * ‖z n‖ := by
    filter_upwards [ht.eventually (gt_mem_nhds hlt)] with n hn
    have hz : z (n+1) = A n (z n) := by unfold z; rw [segment_succ, Nat.zero_add]; rfl
    rw [hz]
    apply (kernel_step hU (hker n)).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (add_le_add (add_le_add (h n) le_rfl)
      (mul_le_mul_of_nonneg_left (hnear n) (abs_nonneg _))).trans (le_of_lt hn)
  obtain ⟨M, hM, hz⟩ := exponential_of_eventual hθ hc
  exact ⟨M, θ, hM, hθ.le, hθ1, hz⟩

/-- Every physically decaying variation is killed by the signed limit. -/
theorem kernel_of_decay {A : ℕ → EndR} {L : EndR} {b : ℝ} {v : E}
    (hb : 1 < |b|) (hL : Tendsto (segment (fun i => b⁻¹ • A i) 0) atTop (𝓝 L))
    (h : Tendsto (fun n => segment A 0 n v) atTop (𝓝 0)) : L v = 0 := by
  have ht : Tendsto (fun n => (b⁻¹)^n • segment A 0 n v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hm := tendsto_zero_iff_norm_tendsto_zero.mp h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => norm_nonneg _) ?_
    intro n
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (root_small hb).le)
  have ht' : Tendsto (fun n => segment (fun i => b⁻¹ • A i) 0 n v) atTop (𝓝 (L v)) :=
    (ContinuousLinearMap.apply ℝ E v).continuous.continuousAt.tendsto.comp hL
  apply tendsto_nhds_unique_of_eventuallyEq ht' ht
  exact Eventually.of_forall fun n => by dsimp only; rw [segment_smul]; rfl

omit [NormedSpace ℝ E] in
theorem tends_to_zero_of_decay {z : ℕ → E}
    (h : ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ, ‖z n‖ ≤ C * q^n) :
    Tendsto z atTop (𝓝 0) := by
  obtain ⟨C, q, _, hq, hq1, hc⟩ := h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul C
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) hc

end Decay

section HalfStay

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "EndR" => E →L[ℝ] E

omit [FiniteDimensional ℝ E] in
theorem expanding_decomposition (U : EndR) {b : ℝ} (hb : 1 < |b|) :
    U = b⁻¹ • (1 : EndR) + (b-b⁻¹) • expanding U b := by
  have hd : b - b⁻¹ ≠ 0 := sub_ne_zero.mpr fun h =>
    (ne_of_gt (lt_trans (root_small hb) hb)) (congrArg abs h)
  rw [expanding, smul_inv_smul₀ hd, add_sub_cancel]

omit [FiniteDimensional ℝ E] in
theorem expanding_image {U : EndR} {b : ℝ} (hb : 1 < |b|)
    (hp : expanding U b * expanding U b = expanding U b) (v : E) :
    v ∈ LinearMap.range (expanding U b).toLinearMap ↔ U v = b • v := by
  let P := expanding U b
  have hu : U v = b⁻¹ • v + (b-b⁻¹) • P v := by
    exact DFunLike.congr_fun (expanding_decomposition U hb) v
  have hd : b - b⁻¹ ≠ 0 := sub_ne_zero.mpr fun h =>
    (ne_of_gt (lt_trans (root_small hb) hb)) (congrArg abs h)
  constructor
  · intro hv
    have hfix : P v = v := by
      obtain ⟨x, rfl⟩ := hv
      exact DFunLike.congr_fun hp x
    rw [hu, hfix, ← add_smul, add_sub_cancel]
  · intro hv
    have hfix : P v = v := by
      apply smul_right_injective E hd
      dsimp only
      rw [sub_smul (b : ℝ) b⁻¹ v, ← hv, hu, add_sub_cancel_left]
    exact ⟨v, hfix⟩

/-- The signed normalized powers of every geometric perturbation of a
hyperbolic period have a rank-one limit. Its range is the expanding line,
and its kernel is exactly the line of exponentially decaying physical
solutions. The subproduct estimate uses the positive divisor `|b|`. -/
theorem hyperbolic_half {A : ℕ → EndR} {U : EndR} {C q : ℝ}
    (hE : finrank ℝ E = 2) (hU : U.det = 1) (ht : 2 < |Elliptic.tr U|)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ j, ‖A j - U‖ ≤ C * q^j) (hA : ∀ i, (A i).det = 1) :
    ∃ (b D : ℝ) (L : EndR), 1 < |b| ∧ b + b⁻¹ = Elliptic.tr U ∧
      0 ≤ D ∧ (∀ r n, ‖segment A r n‖ ≤ D * |b|^n) ∧
      Tendsto (fun n => (b⁻¹)^n • segment A 0 n) atTop (𝓝 L) ∧
      L ≠ 0 ∧ finrank ℝ (LinearMap.range L.toLinearMap) = 1 ∧
      finrank ℝ (LinearMap.ker L.toLinearMap) = 1 ∧
      (∀ v, v ∈ LinearMap.range L.toLinearMap ↔ U v = b • v) ∧
      (∀ v, L v = 0 ↔ ∃ M θ : ℝ, 0 ≤ M ∧ 0 ≤ θ ∧ θ < 1 ∧
        ∀ n : ℕ, ‖segment A 0 n v‖ ≤ M * θ^n) := by
  obtain ⟨b, hb, htr⟩ := expanding_root ht
  have hb0 := root_ne_zero hb
  obtain ⟨hp, hp0, hp1, hs⟩ := expanding_properties hE hU hb htr
  let B : ℕ → EndR := fun j => b⁻¹ • A j
  have hB (j : ℕ) : ‖B j - b⁻¹ • U‖ ≤ C * q^j := by
    rw [show B j = b⁻¹ • A j from rfl, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (root_small hb).le).trans (h j)
  have hunit (j : ℕ) : IsUnit (B j) := by
    apply unit_of_det_ne_zero
    change LinearMap.det (b⁻¹ • A j).toLinearMap ≠ 0
    have hj : LinearMap.det (A j).toLinearMap = 1 := hA j
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, hj, mul_one]
    exact pow_ne_zero _ (inv_ne_zero hb0)
  obtain ⟨D, L, hD, hbound, hlimit, hnear, him, hcut, hne⟩ :=
    hyperbolic_products hp hp0 (sq_nonneg _) (root_small_sq hb) hs hC hq hq1 hB hunit
  obtain ⟨hrange, hr, hk⟩ := rank_one hE hp hp1 (hne 0) (him 0)
  refine ⟨b, D, L 0, hb, htr, hD, ?_, ?_, hne 0, hr, hk, ?_, ?_⟩
  · intro r n
    have hbn := hbound r n
    dsimp only [B] at hbn
    rw [segment_smul, norm_smul, Real.norm_eq_abs, abs_pow, abs_inv, inv_pow,
      inv_mul_eq_div] at hbn
    exact (div_le_iff₀ (pow_pos (abs_pos.mpr hb0) n)).mp hbn
  · exact (hlimit 0).congr' (Eventually.of_forall fun n => segment_smul b⁻¹ A 0 n)
  · intro v
    rw [hrange]
    exact expanding_image hb hp v
  · intro v
    constructor
    · exact decay_of_kernel hb hq hq1 (expanding_decomposition U hb) h hnear
        (fun n => by simpa only [Nat.zero_add] using hcut 0 n)
    · exact fun hv => kernel_of_decay hb (hlimit 0) (tends_to_zero_of_decay hv)

end HalfStay


section Concatenation

variable {R : Type*} [Monoid R]

theorem segment_range (A : ℕ → R) (r n : ℕ) :
    orderedProduct A (List.range' r n) = segment A r n := by
  induction n with
  | zero => simp [orderedProduct]
  | succ n ih =>
    rw [List.range'_1_concat, ordered_append, ih, segment_succ]
    simp [orderedProduct]

theorem segment_interval {G : Type*} [Group G] (A : ℕ → G) (r n : ℕ) :
    intervalTransfer A r (r+n) = segment A r n := by
  rw [intervalTransfer, Nat.add_sub_cancel_left, segment_range]

theorem segment_shift (A : ℕ → R) (s r n : ℕ) :
    segment (fun i => A (s+i)) r n = segment A (s+r) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [segment_succ, segment_succ A, ih, Nat.add_assoc]

end Concatenation

section BandBound

variable {R : Type*} [NormedRing R] [NormOneClass R]

/-- A bound on every normalized subproduct between two specified marks. -/
def Subproducts (A : ℕ → R) (s t : ℕ) (C : ℝ) : Prop :=
  ∀ r n, s ≤ r → r+n ≤ t → ‖segment A r n‖ ≤ C

omit [NormOneClass R] in
theorem Subproducts.append {A : ℕ → R} {s t u : ℕ} {C D : ℝ}
    (ha : Subproducts A s t C) (hb : Subproducts A t u D)
    (hc : 1 ≤ C) (hd : 1 ≤ D) :
    Subproducts A s u (C * D) := by
  intro r n hr hn
  by_cases hl : r+n ≤ t
  · exact (ha r n hr hl).trans (le_mul_of_one_le_right (by linarith) hd)
  by_cases hm : t ≤ r
  · exact (hb r n hm hn).trans (le_mul_of_one_le_left (by linarith) hc)
  rw [show n = (t-r) + (r+n-t) by omega, segment_add, Nat.add_sub_of_le (by omega : r ≤ t)]
  apply (norm_mul_le _ _).trans
  rw [mul_comm C D]
  exact mul_le_mul (hb t (r+n-t) le_rfl (by omega))
    (ha r (t-r) hr (by omega)) (norm_nonneg _) (by linarith)

/-- A band with at most `M` consecutive pieces, where a piece is one
half-stay or one central flight. Empty bands and zero lengths are allowed. -/
theorem band_subproducts {A : ℕ → R} {t : ℕ → ℕ} {k M : ℕ} {C : ℝ}
    (hc : 1 ≤ C) (hk : k ≤ M)
    (h : ∀ i < k, Subproducts A (t i) (t (i+1)) C) :
    Subproducts A (t 0) (t k) (C^M) := by
  have aux (m : ℕ) (hm : m ≤ k) : Subproducts A (t 0) (t m) (C^m) := by
    induction m with
    | zero =>
      intro r n hr hn
      have hz : n = 0 := by omega
      simp [hz]
    | succ m ih =>
      rw [pow_succ]
      exact (ih (by omega)).append (h m hm) (one_le_pow₀ hc) hc
  intro r n hr hn
  exact (aux k le_rfl r n hr hn).trans (pow_le_pow_right₀ hc hk)

end BandBound

section Parameters

variable {X R : Type*} [TopologicalSpace X] [NormedRing R]

theorem continuous_segment {A : X → ℕ → R} (hA : ∀ i, Continuous (fun x => A x i))
    (r n : ℕ) : Continuous (fun x => segment (A x) r n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (hA _).mul ih

variable [CompleteSpace R]

/-- The factored limits on the elliptic parameter region vary continuously
whenever the powers in both directions have a common upper bound. -/
theorem elliptic_family {A : X → ℕ → R} {U V : X → R} {K C q : ℝ}
    (hA : ∀ i, Continuous (fun x => A x i)) (hV : Continuous V)
    (hvu : ∀ x, V x * U x = 1) (hK : 0 ≤ K)
    (hU : ∀ x, ∀ n : ℕ, ‖U x ^ n‖ ≤ K) (hVi : ∀ x, ∀ n : ℕ, ‖V x ^ n‖ ≤ K)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ x j, ‖A x j - U x‖ ≤ C * q^j) :
    ∃ L : X → R, Continuous L ∧
      TendstoUniformly (fun n x => V x ^ n * segment (A x) 0 n) L atTop := by
  obtain ⟨D, hD, hb, he⟩ := geometric_uniform_products hK hU hC hq hq1 h
  choose L _ hlim using fun x =>
    elliptic_limit (hvu x) (hVi x) hK hD hq hq1 (hb x) (he x) 0
  have ht : TendstoUniformly (fun n x => V x ^ n * segment (A x) 0 n) L atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(scaled_geometric_limit hq hq1 (K*D^2) 0).eventually
      (gt_mem_nhds hε)] with n hn x
    rw [dist_eq_norm]
    exact (hlim x n).trans_lt hn
  exact ⟨L, ht.continuous (Eventually.frequently (Eventually.of_forall
    fun n => (hV.pow n).mul (continuous_segment hA 0 n))), ht⟩

/-- A uniform gap on a family of signed normalized hyperbolic returns gives
a continuous limit whenever the individual factors are continuous.
The assumptions describe the signed normal forms and their geometric tail
error. The limiting spaces need no a priori choice of basis as parameters vary. -/
theorem hyperbolic_family [NormedAlgebra ℝ R] {A : X → ℕ → R} {P U : X → R}
    {d : X → ℝ} {K C q θ : ℝ} (hA : ∀ i, Continuous (fun x => A x i))
    (hK : 0 ≤ K) (hp : ∀ x, P x * P x = P x)
    (hP : ∀ x, ‖P x‖ + ‖1 - P x‖ ≤ K)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hd : ∀ x, 0 ≤ d x ∧ d x ≤ θ)
    (hu : ∀ x, U x = P x + d x • (1 - P x))
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ x j, ‖A x j - U x‖ ≤ C * q^j) :
    ∃ L : X → R, Continuous L ∧
      TendstoUniformly (fun n x => segment (A x) 0 n) L atTop := by
  have hU (x : X) (n : ℕ) : ‖U x ^ n‖ ≤ K :=
    (split_bound (hp x) (hd x).1 ((hd x).2.trans_lt hθ1) (hu x) n).trans (hP x)
  obtain ⟨D, hD, hb, he⟩ := geometric_uniform_products hK hU hC hq hq1 h
  have hex (x : X) : ∃ L : R, Tendsto (segment (A x) 0) atTop (𝓝 L) ∧
      ∀ n, ‖L - P x * segment (A x) 0 n‖ ≤ D^2 * q^(0+n) := by
    have hlim := split_tendsto (hp x) (hd x).1 ((hd x).2.trans_lt hθ1) (hu x)
    exact limit_by_replacement (model := fun n m => U x ^ m * segment (A x) 0 n)
      (scaled_geometric_limit hq hq1 _ 0) (fun n => hlim.mul_const (segment (A x) 0 n))
      (replace_after hD hq (hb x) (he x) 0)
  choose L _ hlim using hex
  have ht : TendstoUniformly (fun n x => segment (A x) 0 n) L atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htq := scaled_geometric_limit hq hq1 (D^2) 0
    have htθ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1).mul_const K).mul_const D
    have ht := htq.add (htq.add htθ)
    rw [zero_mul, zero_mul, add_zero, add_zero] at ht
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    filter_upwards [eventually_ge_atTop (N+N)] with n hn x
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
    have hm : d x ^ m ≤ θ^N :=
      (pow_le_pow_left₀ (hd x).1 (hd x).2 m).trans (pow_le_pow_of_le_one hθ hθ1.le (by omega))
    have hk : ‖1 - P x‖ ≤ K := (le_add_of_nonneg_left (norm_nonneg _)).trans (hP x)
    rw [dist_eq_norm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (P x * segment (A x) 0 N) _).trans_lt
    apply lt_of_le_of_lt _ hN
    refine add_le_add (hlim x N) ?_
    rw [norm_sub_rev]
    refine (hyperbolic_replacement hD hq (hb x) (he x) (hp x)
      (hd x).1 (hu x) 0 N m).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul hm hk (norm_nonneg _) (pow_nonneg hθ N)) hD)
  exact ⟨L, ht.continuous (Eventually.frequently (Eventually.of_forall
    fun n => continuous_segment hA 0 n)), ht⟩

end Parameters

end Kirchhoff.Cascade.Products
