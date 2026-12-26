module

public import Kirchhoff.Dynamics.LinearInverse
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exponential splitting from a bilateral inverse

A single impulse splits the fibre at the impulse time into traces of bounded
forward and backward variations. Multiplying a bounded variation by a clipped
integer ramp improves its tail bound by a factor of two after any block longer
than twice the inverse bound. This argument needs no bound for the individual
inverse matrices. A preserved nondegenerate form forces both traces to have
half the dimension of the fibre.
-/

noncomputable section

open Filter Topology Module
open Kirchhoff.Bilateral

namespace Kirchhoff.Dichotomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : ℤ → V →L[ℝ] V} {K B : ℝ} {k : ℤ} {x : ℤ → V}

/-- Bounded solutions on a prescribed set of step indices. Values outside
the required steps can be padded by zero. -/
def traces (A : ℤ → V →L[ℝ] V) (k : ℤ) (s : Set ℤ) : Submodule ℝ V where
  carrier := {v | ∃ (z : ℤ → V) (C : ℝ), z k = v ∧ (∀ n, ‖z n‖ ≤ C) ∧
    ∀ n ∈ s, z (n+1) = A n (z n)}
  zero_mem' := ⟨fun _ => 0, 0, rfl, fun _ => by simp, fun _ _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨u,M,rfl,hu,heu⟩ ⟨v,N,rfl,hv,hev⟩
    refine ⟨fun n => u n + v n, M + N, rfl,
      fun n => (norm_add_le _ _).trans (add_le_add (hu n) (hv n)), ?_⟩
    intro n hn
    simp only [map_add, heu n hn, hev n hn]
  smul_mem' := by
    rintro a _ ⟨u,M,rfl,hu,heu⟩
    refine ⟨fun n => a • u n, ‖a‖ * M, rfl, ?_, ?_⟩
    · intro n
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _)
    · intro n hn
      simp only [map_smul, heu n hn]

/-- Bounded forward orbit starting at step `k`. -/
def forward (A : ℤ → V →L[ℝ] V) (k : ℤ) : Submodule ℝ V := traces A k (Set.Ici k)

/-- Bounded backward orbit ending at step `k`. -/
def backward (A : ℤ → V →L[ℝ] V) (k : ℤ) : Submodule ℝ V := traces A k (Set.Iio k)

/-- The kernel test in the matching problem directly rules out an intersection
of the forward and backward tangent spaces. -/
theorem disjoint_of_kernel
    (hk : ∀ z : ℤ → V, (∃ C : ℝ, ∀ n, ‖z n‖ ≤ C) →
      (∀ n, z (n+1) = A n (z n)) → z = 0) (k : ℤ) :
    Disjoint (forward A k) (backward A k) := by
  rw [Submodule.disjoint_def]
  rintro w ⟨u,M,hu,hM,eu⟩ ⟨v,N,hv,hN,ev⟩
  let z := fun n => if k ≤ n then u n else v n
  have left (n) (hn : n ≤ k) : z n = v n := by
    rcases hn.eq_or_lt with rfl | hn
    · simp [z, hu, hv]
    · simp [z, not_le.mpr hn]
  have right (n) (hn : k ≤ n) : z n = u n := ite_eq_left hn
  have bounded : ∀ n, ‖z n‖ ≤ max M N := by
    intro n
    rcases le_total k n with hn | hn
    · rw [right n hn]
      exact (hM n).trans (le_max_left ..)
    · rw [left n hn]
      exact (hN n).trans (le_max_right ..)
  have eq : ∀ n, z (n+1) = A n (z n) := by
    intro n
    rcases le_or_gt k n with hn | hn
    · rw [right n hn, right _ (by omega), eu n hn]
    · rw [left n hn.le, left _ (by omega), ev n hn]
  rw [← hu, ← right k le_rfl, hk z ⟨_,bounded⟩ eq]
  rfl

/-- Quantitative trace splitting from an impulse at the common mark. -/
theorem split_impulse (hinv : HasInverse A (fun _ => 1) K) (k : ℤ) (v : V) :
    ∃ s ∈ forward A k, ∃ u ∈ backward A k,
      s + u = v ∧ ‖s‖ ≤ K * ‖v‖ ∧ ‖u‖ ≤ (1+K) * ‖v‖ := by
  let y := fun n : ℤ => if n = k then v else 0
  have hy : ∀ n, 1 * ‖y n‖ ≤ ‖v‖ := by
    intro n
    by_cases h : n = k <;> simp [y, h]
  obtain ⟨z,he,hb,_⟩ := hinv.solve y ‖v‖ hy
  simp only [one_mul] at hb
  have bound : ‖v - z k‖ ≤ (1+K) * ‖v‖ := by
    rw [add_mul, one_mul]
    exact (norm_sub_le ..).trans (add_le_add le_rfl (hb k))
  refine ⟨z k, ⟨z, K * ‖v‖, rfl, hb, ?_⟩, v - z k, ?_, by abel, hb k, bound⟩
  · intro n hn
    have h : n+1 ≠ k := by change k ≤ n at hn; omega
    simpa only [y, ite_eq_right h, add_zero] using he n
  · let u := fun n => y n - z n
    refine ⟨u, (1+K) * ‖v‖, by simp [u,y], ?_, ?_⟩
    · intro n
      rw [add_mul, one_mul]
      exact (norm_sub_le ..).trans (add_le_add (by simpa only [one_mul] using hy n) (hb n))
    · intro n hn
      have h : n ≠ k := ne_of_lt hn
      dsimp only [u]
      rw [he, show y n = 0 from ite_eq_right h, map_sub, map_zero]
      abel

/-- Complementarity includes transversality, with no dimension assumption. -/
theorem isCompl_of_inverse (hinv : HasInverse A (fun _ => 1) K) (k : ℤ) :
    IsCompl (forward A k) (backward A k) := by
  apply IsCompl.of_eq (disjoint_of_kernel hinv.kernel k).eq_bot
  apply top_unique
  intro v _
  obtain ⟨s,hs,u,hu,hsu,_⟩ := split_impulse hinv k v
  exact Submodule.mem_sup.mpr ⟨s,hs,u,hu,hsu⟩

section Ramp

/-- A finitely rising cutoff with integer slopes has residual bounded by
the variation itself. This applies in either direction of time. -/
private theorem ramp_estimate (hinv : HasInverse A (fun _ => 1) K)
    {N : ℕ} (a : ℤ → ℕ) (cap : ∀ n, a n ≤ N)
    (jump : ∀ n, a n ≤ a (n+1) + 1 ∧ a (n+1) ≤ a n + 1)
    (hB : 0 ≤ B) (bd : ∀ n, a n ≠ 0 → ‖x n‖ ≤ B)
    (bj : ∀ n, a (n+1) ≠ a n → ‖x (n+1)‖ ≤ B)
    (step : ∀ n, a n ≠ 0 → x (n+1) = A n (x n)) (n : ℤ) :
    (a n : ℝ) * ‖x n‖ ≤ K * B := by
  let w := fun i => (a i : ℝ) • x i
  let y := fun i => ((a i : ℝ) - (a (i-1) : ℝ)) • x i
  have wb : Bounded (fun _ => 1) w := by
    refine ⟨N * B, fun i => ?_⟩
    simp only [w, one_mul, norm_smul, Real.norm_natCast]
    by_cases hz : a i = 0
    · simp only [hz, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hB
    · exact mul_le_mul (by exact_mod_cast cap i) (bd i hz) (norm_nonneg _) (Nat.cast_nonneg _)
  have yb (i : ℤ) : 1 * ‖y i‖ ≤ B := by
    have hj := jump (i-1)
    rw [sub_add_cancel] at hj
    by_cases he : a i = a (i-1)
    · simpa [y,he] using hB
    have hx := bj (i-1) (by simpa using he)
    rw [sub_add_cancel] at hx
    have hle : |(a i : ℝ) - a (i-1)| ≤ 1 := by
      have h₁ : (a (i-1) : ℝ) ≤ a i + 1 := by exact_mod_cast hj.1
      have h₂ : (a i : ℝ) ≤ a (i-1) + 1 := by exact_mod_cast hj.2
      rw [abs_le]
      constructor <;> linarith
    simp only [y, one_mul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (by simpa using hx)
  have eq (i : ℤ) : w (i+1) = A i (w i) + y (i+1) := by
    simp only [w, y, add_sub_cancel_right, map_smul, sub_smul]
    by_cases hz : a i = 0
    · simp [hz]
    · rw [step i hz]
      abel
  obtain ⟨z,_,hz,hu⟩ := hinv.solve y B yb
  rw [← hu w eq wb] at hz
  simpa only [one_mul, w, norm_smul, Real.norm_natCast] using hz n

private theorem ramp_half {N : ℕ} (hN : 2 * K < N) (hB : 0 ≤ B)
    {t : ℝ} (ht : (N : ℝ) * t ≤ K * B) (hK : 0 ≤ K) : t ≤ B / 2 := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hN.le hB]

theorem forward_half (hinv : HasInverse A (fun _ => 1) K)
    (hx : ∀ n ≥ k, ‖x n‖ ≤ B) (hd : ∀ n ≥ k, x (n+1) = A n (x n))
    {N : ℕ} (hN : 2 * K < N) (n : ℤ) (hn : k + N ≤ n) : ‖x n‖ ≤ B / 2 := by
  have hB := (norm_nonneg _).trans (hx k le_rfl)
  let a := fun i => min N (i-k).toNat
  have est := ramp_estimate hinv a (N := N) (x := x) (fun _ => min_le_left ..)
    (by intro i; dsimp [a]; omega) hB
    (fun i hi => hx i (by dsimp [a] at hi; omega))
    (fun i hi => hx _ (by dsimp [a] at hi; omega))
    (fun i hi => hd i (by dsimp [a] at hi; omega)) n
  rw [show a n = N by dsimp [a]; omega] at est
  exact ramp_half hN hB est hinv.nonneg

theorem backward_half (hinv : HasInverse A (fun _ => 1) K)
    (hx : ∀ n ≤ k, ‖x n‖ ≤ B) (hd : ∀ n < k, x (n+1) = A n (x n))
    {N : ℕ} (hN : 2 * K < N) (n : ℤ) (hn : n ≤ k - N) : ‖x n‖ ≤ B / 2 := by
  have hB := (norm_nonneg _).trans (hx k le_rfl)
  let a := fun i => min N (k-i).toNat
  have est := ramp_estimate hinv a (N := N) (x := x) (fun _ => min_le_left ..)
    (by intro i; dsimp [a]; omega) hB
    (fun i hi => hx i (by dsimp [a] at hi; omega))
    (fun i hi => hx _ (by dsimp [a] at hi; omega))
    (fun i hi => hd i (by dsimp [a] at hi; omega)) n
  rw [show a n = N by dsimp [a]; omega] at est
  exact ramp_half hN hB est hinv.nonneg

end Ramp

section Decay

theorem forward_decay (hinv : HasInverse A (fun _ => 1) K)
    (hx : ∀ n ≥ k, ‖x n‖ ≤ B) (hd : ∀ n ≥ k, x (n+1) = A n (x n))
    {N : ℕ} (hN : 2 * K < N) (m : ℕ) :
    ∀ n ≥ k + (m : ℤ) * N, ‖x n‖ ≤ B * (1/2 : ℝ)^m := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    intro n hn
    have hl : k ≤ k + (m : ℤ) * N := le_add_of_nonneg_right (by positivity)
    have hstep : k + (m : ℤ) * N + N ≤ n := by
      simpa [Nat.cast_succ, add_mul, add_assoc] using hn
    have step := forward_half hinv ih (fun i hi => hd i (hl.trans hi)) hN n hstep
    rw [pow_succ]
    exact step.trans_eq (by ring)

theorem backward_decay (hinv : HasInverse A (fun _ => 1) K)
    (hx : ∀ n ≤ k, ‖x n‖ ≤ B) (hd : ∀ n < k, x (n+1) = A n (x n))
    {N : ℕ} (hN : 2 * K < N) (m : ℕ) :
    ∀ n ≤ k - (m : ℤ) * N, ‖x n‖ ≤ B * (1/2 : ℝ)^m := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    intro n hn
    have hl : k - (m : ℤ) * N ≤ k := sub_le_self _ (by positivity)
    have hstep : k - (m : ℤ) * N - N ≥ n := by
      simpa [Nat.cast_succ, add_mul, sub_sub] using hn
    have step := backward_half hinv ih (fun i hi => hd i (hi.trans_le hl)) hN n hstep
    rw [pow_succ]
    exact step.trans_eq (by ring)

private theorem choose_block (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, B * (1/2 : ℝ)^m < ε := by
  have hb : Tendsto (fun m : ℕ => B * (1/2 : ℝ)^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1:ℝ)/2 < 1 by norm_num)).const_mul B
  exact (hb.eventually (gt_mem_nhds hε)).exists

theorem forward_tendsto_zero (hinv : HasInverse A (fun _ => 1) K)
    (hx : ∀ n ≥ k, ‖x n‖ ≤ B) (hd : ∀ n ≥ k, x (n+1) = A n (x n)) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*K)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := choose_block B hε
  filter_upwards [eventually_ge_atTop (k + (m : ℤ) * N)] with n hn
  rw [dist_zero_right]
  exact (forward_decay hinv hx hd hN m n hn).trans_lt hm

theorem backward_tendsto_zero (hinv : HasInverse A (fun _ => 1) K)
    (hx : ∀ n ≤ k, ‖x n‖ ≤ B) (hd : ∀ n < k, x (n+1) = A n (x n)) :
    Tendsto x atBot (𝓝 0) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*K)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := choose_block B hε
  filter_upwards [eventually_le_atBot (k - (m : ℤ) * N)] with n hn
  rw [dist_zero_right]
  exact (backward_decay hinv hx hd hN m n hn).trans_lt hm

end Decay

section Pairing

variable {Ω : ℤ → LinearMap.BilinForm ℝ V} {C : ℝ}

private theorem conserved {y : ℤ → V} {m n : ℤ}
    (hp : ∀ j v w, Ω (j+1) (A j v) (A j w) = Ω j v w) (h : m ≤ n)
    (hx : ∀ j ∈ Set.Ico m n, x (j+1) = A j (x j))
    (hy : ∀ j ∈ Set.Ico m n, y (j+1) = A j (y j)) :
    Ω n (x n) (y n) = Ω m (x m) (y m) := by
  have aux : ∀ d : ℕ, m + d ≤ n → Ω (m+d) (x (m+d)) (y (m+d)) = Ω m (x m) (y m) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hle
      have hmem : m + d ∈ Set.Ico m n := ⟨by omega, by omega⟩
      rw [Nat.cast_succ, ← add_assoc, hx _ hmem, hy _ hmem, hp, ih (by omega)]
  have H := aux (n-m).toNat (by omega)
  rwa [show m + ((n-m).toNat : ℤ) = n by omega] at H

private theorem pair_zero {y : ℤ → V} {l : Filter ℤ} [NeBot l] {a : ℝ}
    (hb : ∀ n v w, |Ω n v w| ≤ C * ‖v‖ * ‖w‖)
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0))
    (he : ∀ᶠ n in l, Ω n (x n) (y n) = a) : a = 0 := by
  have lim : Tendsto (fun n => C * ‖x n‖ * ‖y n‖) l (𝓝 0) := by
    simpa using (hx.norm.const_mul C).mul hy.norm
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto lim
  filter_upwards [he] with n hn
  rw [← hn]
  exact hb n _ _

/-- The form may vary from fibre to fibre, provided it is uniformly bounded.
Thus finite changes of local section coordinates are allowed. -/
theorem forward_isotropic (hinv : HasInverse A (fun _ => 1) K)
    (hp : ∀ n v w, Ω (n+1) (A n v) (A n w) = Ω n v w)
    (hb : ∀ n v w, |Ω n v w| ≤ C * ‖v‖ * ‖w‖) (k : ℤ) :
    forward A k ≤ (Ω k).orthogonal (forward A k) := by
  rintro _ ⟨y,M,rfl,hy,ey⟩ _ ⟨x,N,rfl,hx,ex⟩
  apply pair_zero hb (forward_tendsto_zero hinv (k := k) (fun i _ => hx i) ex)
    (forward_tendsto_zero hinv (k := k) (fun i _ => hy i) ey)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact conserved hp hn (fun i hi => ex i hi.1) (fun i hi => ey i hi.1)

theorem backward_isotropic (hinv : HasInverse A (fun _ => 1) K)
    (hp : ∀ n v w, Ω (n+1) (A n v) (A n w) = Ω n v w)
    (hb : ∀ n v w, |Ω n v w| ≤ C * ‖v‖ * ‖w‖) (k : ℤ) :
    backward A k ≤ (Ω k).orthogonal (backward A k) := by
  rintro _ ⟨y,M,rfl,hy,ey⟩ _ ⟨x,N,rfl,hx,ex⟩
  apply pair_zero hb (backward_tendsto_zero hinv (k := k) (fun i _ => hx i) ex)
    (backward_tendsto_zero hinv (k := k) (fun i _ => hy i) ey)
  filter_upwards [eventually_le_atBot k] with n hn
  exact (conserved hp hn (fun i hi => ex i hi.2) (fun i hi => ey i hi.2)).symm

variable [FiniteDimensional ℝ V]

theorem isotropic_finrank_le {Q : LinearMap.BilinForm ℝ V} (hQ : Q.Nondegenerate)
    {U : Submodule ℝ V} (hU : U ≤ Q.orthogonal U) :
    2 * finrank ℝ U ≤ finrank ℝ V := by
  have h := Submodule.finrank_mono hU
  rw [LinearMap.BilinForm.finrank_orthogonal hQ] at h
  have := U.finrank_le
  omega

/-- Both half-line trace spaces have half the ambient dimension. This
includes the two-dimensional and the four-dimensional energy sections. -/
theorem half_dimensions (hinv : HasInverse A (fun _ => 1) K)
    (hp : ∀ n v w, Ω (n+1) (A n v) (A n w) = Ω n v w)
    (hb : ∀ n v w, |Ω n v w| ≤ C * ‖v‖ * ‖w‖) (hk : (Ω k).Nondegenerate) :
    2 * finrank ℝ (forward A k) = finrank ℝ V ∧
    2 * finrank ℝ (backward A k) = finrank ℝ V := by
  have hs := isotropic_finrank_le hk (forward_isotropic hinv hp hb k)
  have hu := isotropic_finrank_le hk (backward_isotropic hinv hp hb k)
  have hsum := Submodule.finrank_add_eq_of_isCompl (isCompl_of_inverse hinv k)
  omega

/-- For the alternative matching argument, known half-dimensional tangent
spaces and the bounded kernel test already imply transversality. -/
theorem transverse_of_kernel
    (hk : ∀ z : ℤ → V, (∃ C : ℝ, ∀ n, ‖z n‖ ≤ C) →
      (∀ n, z (n+1) = A n (z n)) → z = 0)
    {S U : Submodule ℝ V} (hs : S ≤ forward A k) (hu : U ≤ backward A k)
    (hd : finrank ℝ V ≤ finrank ℝ S + finrank ℝ U) : IsCompl S U :=
  (Submodule.isCompl_iff_disjoint S U hd).mpr ((disjoint_of_kernel hk k).mono hs hu)

end Pairing

end Kirchhoff.Dichotomy
