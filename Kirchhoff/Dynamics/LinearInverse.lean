module

public import Kirchhoff.Dynamics.Mixed
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Bilateral linear equations in the certificate frames

The two rows of the linearized update belong to different time indices.
This distinction matters for the estimate in exponentially weighted norms.
We first prove a weighted contraction principle, then apply the two row tests.
-/

noncomputable section
open BoundedContinuousFunction
open scoped NNReal

namespace Kirchhoff.Bilateral

section Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weighted sup norm is finite, expressed without a choice of bound. -/
def Bounded (w : ℤ → ℝ) (x : ℤ → E) : Prop :=
  ∃ M : ℝ, ∀ n, w n * ‖x n‖ ≤ M

private def unscale (w : ℤ → ℝ) (x : ℤ →ᵇ E) (n : ℤ) : E := (w n)⁻¹ • x n

private lemma scale_unscale {w : ℤ → ℝ} (hw : ∀ n, 0 < w n) (x : ℤ →ᵇ E) (n : ℤ) :
    w n • unscale w x n = x n :=
  smul_inv_smul₀ (hw n).ne' _

private lemma scale_norm {w : ℝ} (hw : 0 < w) (z : E) : ‖w • z‖ = w * ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw]

private lemma unscale_le {w : ℤ → ℝ} (hw : ∀ n, 0 < w n) (x : ℤ →ᵇ E) (n : ℤ) :
    w n * ‖unscale w x n‖ ≤ ‖x‖ := by
  rw [← scale_norm (hw n), scale_unscale hw]
  exact x.norm_coe_le_norm n

private lemma unscale_sub_le {w : ℤ → ℝ} (hw : ∀ n, 0 < w n) (x y : ℤ →ᵇ E) (n : ℤ) :
    w n * ‖unscale w x n - unscale w y n‖ ≤ ‖x - y‖ := by
  rw [← scale_norm (hw n), smul_sub, scale_unscale hw, scale_unscale hw]
  exact (x - y).norm_coe_le_norm n

/-- A contraction in the weighted norm has a unique weighted-bounded fixed point.
No lower bound on the weights, other than positivity at each site, is required. -/
theorem weighted_fixedPoint [CompleteSpace E] {w : ℤ → ℝ}
    (hw : ∀ n, 0 < w n) (T : (ℤ → E) → ℤ → E)
    {δ C : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hT : ∀ (x y : ℤ → E) (M : ℝ), (∀ n, w n * ‖x n - y n‖ ≤ M) →
      ∀ n, w n * ‖T x n - T y n‖ ≤ δ * M)
    (h0 : ∀ n, w n * ‖T 0 n‖ ≤ C) :
    ∃ x, T x = x ∧ (∀ n, w n * ‖x n‖ ≤ C / (1 - δ)) ∧
      ∀ y, T y = y → Bounded w y → y = x := by
  let F : (ℤ →ᵇ E) → ℤ → E := fun z n => w n • T (unscale w z) n
  have hF (z v : ℤ →ᵇ E) (n : ℤ) : ‖F z n - F v n‖ ≤ δ * ‖z - v‖ := by
    dsimp only [F]
    rw [← smul_sub, scale_norm (hw n)]
    exact hT _ _ _ (unscale_sub_le hw z v) n
  have hF0 (n : ℤ) : ‖F 0 n‖ ≤ C := by
    have h : unscale w (0 : ℤ →ᵇ E) = 0 := by
      funext j
      change (w j)⁻¹ • (0 : E) = 0
      rw [smul_zero]
    dsimp only [F]
    rw [h, scale_norm (hw n)]
    exact h0 n
  have hFb (z : ℤ →ᵇ E) (n : ℤ) : ‖F z n‖ ≤ δ * ‖z‖ + C := by
    have h := hF z 0 n
    rw [sub_zero] at h
    exact (norm_le_norm_sub_add (F z n) (F 0 n)).trans (add_le_add h (hF0 n))
  let G : (ℤ →ᵇ E) → (ℤ →ᵇ E) :=
    fun z => ofNormedAddCommGroupDiscrete (F z) _ (hFb z)
  have hG : ContractingWith (⟨δ, hδ⟩ : ℝ≥0) G := by
    refine ⟨NNReal.coe_lt_coe.mp hδ', LipschitzWith.of_dist_le_mul fun z v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_le_of_nonempty.mpr (hF z v)
  let z := ContractingWith.fixedPoint G hG
  have hz : G z = z := hG.fixedPoint_isFixedPt
  have hzb : ‖z‖ ≤ C / (1 - δ) := by
    have h := hG.dist_fixedPoint_le 0
    rw [dist_zero_left, dist_zero_left] at h
    exact h.trans (div_le_div_of_nonneg_right (norm_le_of_nonempty.mpr hF0)
      (sub_nonneg.mpr hδ'.le))
  refine ⟨unscale w z, ?_, fun n => (unscale_le hw z n).trans hzb, ?_⟩
  · funext n
    have he : w n • T (unscale w z) n = z n := congrArg (fun u : ℤ →ᵇ E => u n) hz
    change T (unscale w z) n = (w n)⁻¹ • z n
    rw [← he, inv_smul_smul₀ (hw n).ne']
  · rintro y hy ⟨M,hM⟩
    let v : ℤ →ᵇ E := ofNormedAddCommGroupDiscrete (fun n => w n • y n) M
      (fun n => by rw [scale_norm (hw n)]; exact hM n)
    have hv : unscale w v = y := by
      funext n
      exact inv_smul_smul₀ (hw n).ne' _
    have hv' : G v = v := by
      ext n
      change w n • T (unscale w v) n = w n • y n
      rw [hv, hy]
    rw [← hv, show v = z from hG.fixedPoint_unique hv']

end Weighted

/-- Positive weights with both adjacent weight ratios bounded by `q`. -/
structure Admissible (w : ℤ → ℝ) (q : ℝ) : Prop where
  pos : ∀ n, 0 < w n
  one_le : 1 ≤ q
  next : ∀ n, w n ≤ q * w (n + 1)
  prev : ∀ n, w n ≤ q * w (n - 1)

theorem admissible_one : Admissible (fun _ => 1) 1 :=
  ⟨fun _ => one_pos, le_rfl, fun _ => (one_mul _).symm.le, fun _ => (one_mul _).symm.le⟩

/-- Two by two matrices and signed row scalings in the local frames. -/
structure Rows where
  a : ℤ → ℝ
  b : ℤ → ℝ
  c : ℤ → ℝ
  d : ℤ → ℝ
  s : ℤ → ℝ

namespace Rows

variable (R : Rows) {γ q : ℝ} {w : ℤ → ℝ}

/-- Absolute row sums of the linearized mixed update. -/
def Tested (γ : ℝ) : Prop := ∀ n,
  |1 - R.s n * R.a n| + |R.s n * R.b n| + |R.s n| ≤ γ ∧
  |R.c n| + |R.d n| ≤ γ

/-- The matrix action before row scaling. -/
def act (n : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (R.a n * p.1 + R.b n * p.2, R.c n * p.1 + R.d n * p.2)

private def update (y z : ℤ → ℝ × ℝ) (n : ℤ) : ℝ × ℝ :=
  ((1 - R.s n * R.a n) * (z n).1 - (R.s n * R.b n) * (z n).2 +
      R.s n * (z (n + 1)).1 - R.s n * (y (n + 1)).1,
   R.c (n - 1) * (z (n - 1)).1 + R.d (n - 1) * (z (n - 1)).2 + (y n).2)

variable {R}

lemma Tested.nonneg (h : R.Tested γ) : 0 ≤ γ :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h 0).2

lemma Tested.scale_le (h : R.Tested γ) (n : ℤ) : |R.s n| ≤ γ :=
  (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (h n).1

lemma Tested.scale_ne (h : R.Tested γ) (hγ : γ < 1) (n : ℤ) : R.s n ≠ 0 := by
  intro h0
  have h1 := (h n).1
  simp [h0] at h1
  exact hγ.not_ge h1

private lemma fixed_iff (h : R.Tested γ) (hγ : γ < 1) (y z : ℤ → ℝ × ℝ) :
    R.update y z = z ↔ ∀ n, z (n + 1) = R.act n (z n) + y (n + 1) := by
  constructor
  · intro hfix n
    refine Prod.ext ?_ ?_
    · have h₁ := congrArg Prod.fst (congrFun hfix n)
      dsimp only [update] at h₁
      apply mul_left_cancel₀ (h.scale_ne hγ n)
      dsimp only [act, Prod.fst_add]
      linarith only [h₁]
    · have h₂ := congrArg Prod.snd (congrFun hfix (n + 1))
      simpa only [update, act, Prod.snd_add, add_sub_cancel_right] using h₂.symm
  · intro he
    funext n
    refine Prod.ext ?_ ?_
    · have h₁ := congrArg Prod.fst (he n)
      dsimp only [act, Prod.fst_add] at h₁
      dsimp only [update]
      rw [h₁]
      ring
    · have h₂ := congrArg Prod.snd (he (n - 1))
      simpa only [update, act, Prod.snd_add, sub_add_cancel] using h₂.symm

private lemma update_sub (R : Rows) (y x z : ℤ → ℝ × ℝ) (n : ℤ) :
    R.update y x n - R.update y z n = R.update 0 (x - z) n := by
  apply Prod.ext <;> simp [update] <;> ring

private lemma components {p : ℝ × ℝ} {u M : ℝ} (hu : 0 ≤ u) :
    u * ‖p‖ ≤ M ↔ u * |p.1| ≤ M ∧ u * |p.2| ≤ M := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, mul_max_of_nonneg _ _ hu, max_le_iff]

private lemma wmul {u M v : ℝ} (hv : u * |v| ≤ M) (a : ℝ) : u * |a * v| ≤ |a| * M := by
  rw [abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

private lemma adjacent {x : ℤ → ℝ × ℝ} {M : ℝ}
    (hw : Admissible w q) (hx : ∀ n, w n * ‖x n‖ ≤ M)
    {i j : ℤ} (hij : w i ≤ q * w j) : w i * ‖x j‖ ≤ q * M := by
  calc
    _ ≤ q * w j * ‖x j‖ := mul_le_mul_of_nonneg_right hij (norm_nonneg _)
    _ = q * (w j * ‖x j‖) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hx j) (zero_le_one.trans hw.one_le)

private lemma upper_row {a b c x y z u M : ℝ} (hu : 0 ≤ u)
    (hx : u * |x| ≤ M) (hy : u * |y| ≤ M) (hz : u * |z| ≤ M)
    (hr : |a| + |b| + |c| ≤ γ) : u * |a * x - b * y + c * z| ≤ γ * M := by
  calc
    _ ≤ u * (|a * x| + |b * y| + |c * z|) := by
      apply mul_le_mul_of_nonneg_left _ hu
      exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ = u * |a * x| + u * |b * y| + u * |c * z| := by ring
    _ ≤ |a| * M + |b| * M + |c| * M :=
      add_le_add (add_le_add (wmul hx a) (wmul hy b)) (wmul hz c)
    _ = (|a| + |b| + |c|) * M := by ring
    _ ≤ γ * M := mul_le_mul_of_nonneg_right hr ((mul_nonneg hu (abs_nonneg _)).trans hx)

private lemma lower_row {a b x y u M : ℝ} (hu : 0 ≤ u)
    (hx : u * |x| ≤ M) (hy : u * |y| ≤ M)
    (hr : |a| + |b| ≤ γ) : u * |a * x + b * y| ≤ γ * M := by
  calc
    _ ≤ u * (|a * x| + |b * y|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hu
    _ = u * |a * x| + u * |b * y| := mul_add _ _ _
    _ ≤ |a| * M + |b| * M := add_le_add (wmul hx a) (wmul hy b)
    _ = (|a| + |b|) * M := (add_mul _ _ _).symm
    _ ≤ γ * M := mul_le_mul_of_nonneg_right hr ((mul_nonneg hu (abs_nonneg _)).trans hx)

private lemma homogeneous_le (h : R.Tested γ) (hw : Admissible w q)
    {x : ℤ → ℝ × ℝ} {M : ℝ} (hx : ∀ n, w n * ‖x n‖ ≤ M) (n : ℤ) :
    w n * ‖R.update 0 x n‖ ≤ γ * q * M := by
  have hn := (hw.pos n).le
  have hn' : w n ≤ q * w n := le_mul_of_one_le_left hn hw.one_le
  have h₀ := (components hn).mp (adjacent hw hx hn')
  have h₁ := (components hn).mp (adjacent hw hx (hw.next n))
  have h₂ := (components hn).mp (adjacent hw hx (hw.prev n))
  rw [mul_assoc, components hn]
  simp only [update, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, add_zero]
  exact ⟨upper_row hn h₀.1 h₀.2 h₁.1 (h n).1, lower_row hn h₂.1 h₂.2 (h (n - 1)).2⟩

private lemma forcing_le (h : R.Tested γ) (hw : Admissible w q) (hδ : γ * q < 1)
    {y : ℤ → ℝ × ℝ} {M : ℝ} (hy : ∀ n, w n * ‖y n‖ ≤ M) (n : ℤ) :
    w n * ‖R.update y 0 n‖ ≤ M := by
  have hn := (hw.pos n).le
  have hM := (mul_nonneg hn (norm_nonneg _)).trans (hy n)
  have hq := zero_le_one.trans hw.one_le
  rw [components hn]
  simp only [update, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, add_zero,
    zero_sub, abs_neg, zero_add]
  refine ⟨?_, ((components hn).mp (hy n)).2⟩
  apply (wmul ((components hn).mp (adjacent hw hy (hw.next n))).1 (R.s n)).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hM ((mul_le_mul_of_nonneg_right (h.scale_le n) hq).trans hδ.le)

/-- The inverse of the bilateral difference equation in local frames.
The input bound `M` is arbitrary, and uniqueness holds among all solutions
of finite weighted norm, without fixing the value of that norm. -/
theorem Tested.solve (h : R.Tested γ) (hw : Admissible w q) (hδ : γ * q < 1)
    {y : ℤ → ℝ × ℝ} {M : ℝ} (hy : ∀ n, w n * ‖y n‖ ≤ M) :
    ∃ x : ℤ → ℝ × ℝ, (∀ n, x (n + 1) = R.act n (x n) + y (n + 1)) ∧
      (∀ n, w n * ‖x n‖ ≤ M / (1 - γ * q)) ∧
      ∀ z : ℤ → ℝ × ℝ, (∀ n, z (n + 1) = R.act n (z n) + y (n + 1)) →
        Bounded w z → z = x := by
  have hγ : γ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right h.nonneg hw.one_le) hδ
  have hδ₀ := mul_nonneg h.nonneg (zero_le_one.trans hw.one_le)
  have hT (x z : ℤ → ℝ × ℝ) (C : ℝ) (hxz : ∀ n, w n * ‖x n - z n‖ ≤ C) (n : ℤ) :
      w n * ‖R.update y x n - R.update y z n‖ ≤ γ * q * C := by
    rw [update_sub]
    exact homogeneous_le h hw (x := x - z) hxz n
  obtain ⟨x, hx, hxb, hu⟩ :=
    weighted_fixedPoint hw.pos (R.update y) hδ₀ hδ hT (forcing_le h hw hδ hy)
  exact ⟨x, (fixed_iff h hγ y x).mp hx, hxb,
    fun z hz => hu z ((fixed_iff h hγ y z).mpr hz)⟩

end Rows

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative solvability and uniqueness of the bilateral equation.
The unweighted space corresponds to `w = fun _ => 1`. -/
structure HasInverse (A : ℤ → E →L[ℝ] E) (w : ℤ → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  solve : ∀ (y : ℤ → E) (M : ℝ), (∀ n, w n * ‖y n‖ ≤ M) →
    ∃ x : ℤ → E, (∀ n, x (n + 1) = A n (x n) + y (n + 1)) ∧
      (∀ n, w n * ‖x n‖ ≤ K * M) ∧
      ∀ z : ℤ → E, (∀ n, z (n + 1) = A n (z n) + y (n + 1)) →
        Bounded w z → z = x

namespace HasInverse

variable {A : ℤ → E →L[ℝ] E} {K : ℝ} {w : ℤ → ℝ}

theorem unique (h : HasInverse A w K) {x z y : ℤ → E} (hy : Bounded w y)
    (hx : ∀ n, x (n + 1) = A n (x n) + y (n + 1)) (hxb : Bounded w x)
    (hz : ∀ n, z (n + 1) = A n (z n) + y (n + 1)) (hzb : Bounded w z) :
    x = z := by
  obtain ⟨M,hM⟩ := hy
  obtain ⟨_,_,_,hu⟩ := h.solve y M hM
  exact (hu x hx hxb).trans (hu z hz hzb).symm

theorem eq_zero (h : HasInverse A w K) (x : ℤ → E) (hx : Bounded w x)
    (he : ∀ n, x (n + 1) = A n (x n)) : x = 0 := by
  have h0 : Bounded w (0 : ℤ → E) := ⟨0, fun _ => by simp⟩
  exact h.unique h0 (by simpa using he) hx (by simp) h0

/-- Raw homogeneous-kernel test for the planar dynamics. -/
theorem kernel (h : HasInverse A (fun _ => 1) K) (x : ℤ → E)
    (hx : ∃ M : ℝ, ∀ n, ‖x n‖ ≤ M) (he : ∀ n, x (n + 1) = A n (x n)) : x = 0 :=
  h.eq_zero x (by simpa [Bounded] using hx) he

theorem onto (h : HasInverse A (fun _ => 1) K) (y : ℤ → E)
    (hy : ∃ M : ℝ, ∀ n, ‖y n‖ ≤ M) :
    ∃ x : ℤ → E, (∃ M : ℝ, ∀ n, ‖x n‖ ≤ M) ∧
      (∀ n, x (n + 1) = A n (x n) + y (n + 1)) := by
  obtain ⟨M,hM⟩ := hy
  obtain ⟨x,he,hx,_⟩ := h.solve y M (by simpa using hM)
  exact ⟨x, ⟨K * M, by simpa using hx⟩, he⟩

theorem kernel_bounded (h : HasInverse A (fun _ => 1) K)
    (x : ℤ →ᵇ E) (he : ∀ n, x (n + 1) = A n (x n)) : x = 0 := by
  have hx := h.kernel x ⟨‖x‖, x.norm_coe_le_norm⟩ he
  ext n
  exact congrFun hx n

omit [NormedSpace ℝ E] in
private lemma bcf_bounded (x : ℤ →ᵇ E) : Bounded (fun _ => 1) x :=
  ⟨‖x‖, fun n => by rw [one_mul]; exact x.norm_coe_le_norm n⟩

private lemma unique_bcf (h : HasInverse A (fun _ => 1) K) (y x z : ℤ →ᵇ E)
    (hx : ∀ n, x (n + 1) = A n (x n) + y (n + 1))
    (hz : ∀ n, z (n + 1) = A n (z n) + y (n + 1)) : x = z := by
  have he := h.unique (bcf_bounded y) hx (bcf_bounded x) hz (bcf_bounded z)
  ext n
  exact congrFun he n

/-- A bounded linear inverse on the supremum-norm Banach space supplied
by the unweighted estimate. No independent linearity hypothesis is needed. -/
theorem operator (h : HasInverse A (fun _ => 1) K) :
    ∃ S : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E), ‖S‖ ≤ K ∧
      ∀ (y : ℤ →ᵇ E) (n : ℤ), S y (n + 1) = A n (S y n) + y (n + 1) := by
  have hsol (y : ℤ →ᵇ E) : ∃ x : ℤ →ᵇ E,
      (∀ n, x (n + 1) = A n (x n) + y (n + 1)) ∧ ‖x‖ ≤ K * ‖y‖ := by
    obtain ⟨x, he, hx, _⟩ := h.solve y ‖y‖
      (fun n => by rw [one_mul]; exact y.norm_coe_le_norm n)
    simp only [one_mul] at hx
    exact ⟨ofNormedAddCommGroupDiscrete x _ hx, he, norm_le_of_nonempty.mpr hx⟩
  choose S he hs using hsol
  let L : (ℤ →ᵇ E) →ₗ[ℝ] (ℤ →ᵇ E) :=
    { toFun := S
      map_add' := by
        intro x y
        apply h.unique_bcf (x + y) _ _ (he (x + y))
        intro n
        simp only [add_apply, he x n, he y n, map_add]
        abel
      map_smul' := by
        intro c x
        apply h.unique_bcf (c • x) _ _ (he (c • x))
        intro n
        simp only [RingHom.id_apply, smul_apply, he x n, map_smul, smul_add] }
  exact ⟨L.mkContinuous K hs, ContinuousLinearMap.opNorm_le_bound _ h.nonneg hs, he⟩

end HasInverse
end Inverse

section FromEnclosures

variable {γ q : ℝ} {w : ℤ → ℝ}

/-- Matrix entries in the canonical frame and signed scales. -/
def Rows.ofMaps (A : ℤ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (s : ℤ → ℝ) : Rows where
  a n := (A n (1,0)).1
  b n := (A n (0,1)).1
  c n := (A n (1,0)).2
  d n := (A n (0,1)).2
  s := s

lemma Rows.act_ofMaps (A : ℤ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (s : ℤ → ℝ) (n : ℤ) (p : ℝ × ℝ) :
    (Rows.ofMaps A s).act n p = A n p := by
  have hp : p = p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  conv => rhs; rw [hp]
  rw [map_add, map_smul, map_smul]
  ext <;> simp [Rows.act, Rows.ofMaps, mul_comm]

theorem inverse_of_tests {A : ℤ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ} {s : ℤ → ℝ}
    (h : (Rows.ofMaps A s).Tested γ) (hw : Admissible w q) (hδ : γ * q < 1) :
    HasInverse A w (1 / (1 - γ * q)) := by
  refine ⟨(one_div_pos.mpr (sub_pos.mpr hδ)).le, ?_⟩
  intro y M hy
  obtain ⟨x,he,hx,hu⟩ := h.solve hw hδ hy
  simp only [Rows.act_ofMaps] at he hu
  refine ⟨x, he, ?_, hu⟩
  intro n
  rw [div_mul_eq_mul_div, one_mul]
  exact hx n

open Kirchhoff.Mixed

/-- Derivative row tests at every point of the specified sequence of rectangles. -/
theorem tests_of_enclosures {R : ℝ} {l m b c d σ : ℤ → ℝ}
    {G : ℤ → ℝ × ℝ → ℝ × ℝ} {z : ℤ → ℝ × ℝ}
    (h : ∀ n, Bounds R γ (l n) (m n) (b n) (c n) (d n) (σ n))
    (hG : ∀ n, Encloses R (l n) (m n) (b n) (c n) (d n) (σ n) (G n))
    (hz : ∀ n, ‖z n‖ ≤ R) :
    (Rows.ofMaps (fun n => fderiv ℝ (G n) (z n)) (fun n => σ n / m n)).Tested γ := by
  intro n
  obtain ⟨A,hA,he⟩ := hG n (z n) (hz n)
  simp only [Rows.ofMaps, hA.fderiv]
  exact (h n).rows he.lower he.upper he.right he.left he.bottom

/-- The variational equation for the actual sequence of return maps. -/
theorem inverse_of_enclosures {R : ℝ} {l m b c d σ : ℤ → ℝ}
    {G : ℤ → ℝ × ℝ → ℝ × ℝ} {z : ℤ → ℝ × ℝ}
    (h : ∀ n, Bounds R γ (l n) (m n) (b n) (c n) (d n) (σ n))
    (hG : ∀ n, Encloses R (l n) (m n) (b n) (c n) (d n) (σ n) (G n))
    (hz : ∀ n, ‖z n‖ ≤ R) (hw : Admissible w q) (hδ : γ * q < 1) :
    HasInverse (fun n => fderiv ℝ (G n) (z n)) w (1 / (1 - γ * q)) :=
  inverse_of_tests (tests_of_enclosures h hG hz) hw hδ

/-- Unweighted specialization for a bounded itinerary. -/
theorem inverse_of_enclosures_one {R : ℝ} {l m b c d σ : ℤ → ℝ}
    {G : ℤ → ℝ × ℝ → ℝ × ℝ} {z : ℤ → ℝ × ℝ}
    (h : ∀ n, Bounds R γ (l n) (m n) (b n) (c n) (d n) (σ n))
    (hG : ∀ n, Encloses R (l n) (m n) (b n) (c n) (d n) (σ n) (G n))
    (hz : ∀ n, ‖z n‖ ≤ R) :
    HasInverse (fun n => fderiv ℝ (G n) (z n)) (fun _ => 1) (1 / (1 - γ)) := by
  simpa only [mul_one] using
    inverse_of_enclosures h hG hz admissible_one (by simpa using (h 0).rate_lt)

end FromEnclosures

section Weights

/-- The exponential weight at a marked hit `k`. -/
def weight (r : ℝ) (k n : ℤ) : ℝ := Real.exp (-r * |(n : ℝ) - k|)

theorem weight_pos (r : ℝ) (k n : ℤ) : 0 < weight r k n := Real.exp_pos _

@[simp] theorem weight_zero (k : ℤ) : weight 0 k = fun _ => 1 := by
  funext n
  simp [weight]

@[simp] theorem weight_center (r : ℝ) (k : ℤ) : weight r k k = 1 := by
  simp [weight]

private lemma weight_compare {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (k j n : ℤ) :
    weight s k n ≤ Real.exp (r * |(k : ℝ) - j|) * weight r j n := by
  unfold weight
  rw [← Real.exp_add]
  apply Real.exp_monotone
  have h₁ := mul_le_mul_of_nonneg_left (abs_sub_le (n : ℝ) k j) hr
  have h₂ := mul_le_mul_of_nonneg_right hrs (abs_nonneg ((n : ℝ) - k))
  linarith only [h₁,h₂]

theorem admissible_weight {r q : ℝ} (hr : 0 ≤ r) (hq : Real.exp r ≤ q) (k : ℤ) :
    Admissible (weight r k) q := by
  have step (n m : ℤ) (hn : |(n : ℝ) - m| = 1) : weight r k n ≤ q * weight r k m := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hq (weight_pos _ _ _).le)
    unfold weight
    rw [← Real.exp_add]
    apply Real.exp_monotone
    have hh := abs_sub_le (m : ℝ) n k
    rw [abs_sub_comm (m : ℝ) n, hn] at hh
    linarith only [mul_le_mul_of_nonneg_left hh hr]
  refine ⟨weight_pos r k, (Real.one_le_exp_iff.mpr hr).trans hq, fun n => step n _ ?_,
    fun n => step n _ ?_⟩
  · rw [Int.cast_add, Int.cast_one, show (n : ℝ) - (n + 1) = -1 by ring, abs_neg, abs_one]
  · rw [Int.cast_sub, Int.cast_one, sub_sub_cancel, abs_one]

/-- A choice of `ν` for all rates strictly below one. -/
theorem exp_margin {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < 1) :
    0 < (1 - γ) / 8 ∧ γ * Real.exp (4 * ((1 - γ) / 8)) < 1 := by
  have hu : 0 < 4 * ((1 - γ) / 8) := by linarith
  have hv : 4 * ((1 - γ) / 8) < 1 := by linarith
  refine ⟨by linarith, lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Real.exp_bound_div_one_sub_of_interval hu.le hv) hγ) ?_⟩
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ (sub_pos.mpr hv)]
  linarith

/-- The frame inverse is bounded by `481/19` for every weight in
`0 ≤ r ≤ 4ν`, with the single choice `ν = 19/2000`. -/
theorem inverse_certificate_weight {A : ℤ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ} {s : ℤ → ℝ}
    (h : (Rows.ofMaps A s).Tested (231/250)) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 4 * (19/2000)) (k : ℤ) :
    HasInverse A (weight r k) (481/19) := by
  have hq : Real.exp r ≤ 500/481 := by
    apply (Real.exp_monotone hr').trans
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  have hi := inverse_of_tests h (admissible_weight hr hq k) (by norm_num)
  convert hi using 1
  norm_num

variable {E : Type*} [NormedAddCommGroup E]

/-- Larger exponents permit every sequence already controlled with a smaller
exponent, even if the marked hit changes. -/
theorem Bounded.increase {x : ℤ → E} {r s : ℝ} {j : ℤ} (hx : Bounded (weight r j) x)
    (hr : 0 ≤ r) (hrs : r ≤ s) (k : ℤ) : Bounded (weight s k) x := by
  obtain ⟨M,hM⟩ := hx
  refine ⟨Real.exp (r * |(k : ℝ) - j|) * M, fun n => ?_⟩
  apply (mul_le_mul_of_nonneg_right (weight_compare hr hrs k j n) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM n) (Real.exp_pos _).le

/-- Agreement on intersections of any two weighted spaces follows by
uniqueness in the larger space. -/
theorem HasInverse.agree [NormedSpace ℝ E] {A : ℤ → E →L[ℝ] E}
    {j k : ℤ} {r s K L : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h₁ : HasInverse A (weight r j) K) (h₂ : HasInverse A (weight s k) L)
    {x z y : ℤ → E} (hy : Bounded (weight r j) y) (hy' : Bounded (weight s k) y)
    (hx : ∀ n, x (n + 1) = A n (x n) + y (n + 1)) (hxb : Bounded (weight r j) x)
    (hz : ∀ n, z (n + 1) = A n (z n) + y (n + 1)) (hzb : Bounded (weight s k) z) :
    x = z := by
  rcases le_total r s with hrs | hsr
  · exact h₂.unique hy' hx (hxb.increase hr hrs k) hz hzb
  · exact h₁.unique hy hx hxb hz (hzb.increase hs hsr j)

end Weights

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite families of frames, with one uniform constant controlling
both changes of coordinates. -/
theorem finite_frame_bound {ι : Type*} [Finite ι] (B : ι → E ≃L[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ i, ‖(B i).toContinuousLinearMap‖ ≤ C) ∧
      ∀ i, ‖(B i).symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => max ‖(B i).toContinuousLinearMap‖
    ‖(B i).symm.toContinuousLinearMap‖)).bddAbove
  have hc (i : ι) : max ‖(B i).toContinuousLinearMap‖ ‖(B i).symm.toContinuousLinearMap‖ ≤
      max 0 C := (hC (Set.mem_range_self i)).trans (le_max_right _ _)
  exact ⟨_, le_max_left _ _, fun i => (max_le_iff.mp (hc i)).1,
    fun i => (max_le_iff.mp (hc i)).2⟩

private lemma change_bound {C M u : ℝ} {x : E} {B : E ≃L[ℝ] E}
    (hC : 0 ≤ C) (hu : 0 ≤ u) (hB : ‖B.toContinuousLinearMap‖ ≤ C)
    (hx : u * ‖x‖ ≤ M) : u * ‖B x‖ ≤ C * M := by
  calc
    _ ≤ u * (C * ‖x‖) := mul_le_mul_of_nonneg_left
      ((B.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) hu
    _ = C * (u * ‖x‖) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hC

/-- Transport the full inhomogeneous equation through the time-dependent frames.
The input at time `n+1` uses frame `n+1`. The forcing costs the inverse
frame bound, while the recovered solution costs the forward bound. -/
theorem HasInverse.changeFrameBounds {A D : ℤ → E →L[ℝ] E} {w : ℤ → ℝ} {C C' K : ℝ}
    (h : HasInverse A w K) (hw : ∀ n, 0 ≤ w n) (B : ℤ → E ≃L[ℝ] E)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hb : ∀ n, ‖(B n).toContinuousLinearMap‖ ≤ C)
    (hb' : ∀ n, ‖(B n).symm.toContinuousLinearMap‖ ≤ C')
    (hD : ∀ n p, B (n+1) (A n p) = D n (B n p)) :
    HasInverse D w (C * K * C') := by
  refine ⟨mul_nonneg (mul_nonneg hC h.nonneg) hC', ?_⟩
  intro y M hy
  let u (n : ℤ) := (B n).symm (y n)
  have hu (n : ℤ) : w n * ‖u n‖ ≤ C' * M := change_bound hC' (hw n) (hb' n) (hy n)
  obtain ⟨x,he,hx,huq⟩ := h.solve u (C' * M) hu
  refine ⟨fun n => B n (x n), ?_, ?_, ?_⟩
  · intro n
    dsimp only
    rw [he, map_add, hD]
    simp [u]
  · intro n
    rw [mul_assoc, mul_assoc]
    exact change_bound hC (hw n) (hb n) (hx n)
  · rintro z hz ⟨L,hL⟩
    have he' (n : ℤ) :
        (B (n+1)).symm (z (n+1)) = A n ((B n).symm (z n)) + u (n+1) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, map_add, hD, hz]
      simp [u]
    have hv := huq (fun n => (B n).symm (z n)) he'
      ⟨C' * L, fun n => change_bound hC' (hw n) (hb' n) (hL n)⟩
    funext n
    exact (B n).symm_apply_eq.mp (congrFun hv n)

/-- A single common bound for both families of changes of coordinates. -/
theorem HasInverse.changeFrame {A D : ℤ → E →L[ℝ] E} {w : ℤ → ℝ} {C K : ℝ}
    (h : HasInverse A w K) (hw : ∀ n, 0 ≤ w n) (B : ℤ → E ≃L[ℝ] E)
    (hC : 0 ≤ C) (hb : ∀ n, ‖(B n).toContinuousLinearMap‖ ≤ C)
    (hb' : ∀ n, ‖(B n).symm.toContinuousLinearMap‖ ≤ C)
    (hD : ∀ n p, B (n+1) (A n p) = D n (B n p)) :
    HasInverse D w (C * K * C) :=
  h.changeFrameBounds hw B hC hC hb hb' hD

end Frames

section Locality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : ℤ → E →L[ℝ] E} {K L r : ℝ}

/-- The estimate at one marked output, for the bounded solution of an
inhomogeneous equation. -/
theorem HasInverse.localBound {k : ℤ} (h : HasInverse A (weight r k) K) (hr : 0 ≤ r)
    {x y : ℤ → E} {M : ℝ} (he : ∀ n, x (n + 1) = A n (x n) + y (n + 1))
    (hx : ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C) (hy : ∀ n, weight r k n * ‖y n‖ ≤ M) :
    ‖x k‖ ≤ K * M := by
  obtain ⟨z,_,hz,hu⟩ := h.solve y M hy
  have hx₀ : Bounded (weight 0 k) x := by simpa [Bounded] using hx
  rw [hu x he (hx₀.increase le_rfl hr k)]
  simpa using hz k

/-- The Green function for a one-site impulse decays exponentially in both
directions. Center the weight at each output to estimate the same solution. -/
theorem HasInverse.impulse (h : HasInverse A (fun _ => 1) L) (hr : 0 ≤ r)
    (hw : ∀ n, HasInverse A (weight r n) K) (k : ℤ)
    (y : ℤ → E) (hy : ∀ m, m ≠ k → y m = 0) :
    ∃ x : ℤ → E, (∃ C : ℝ, ∀ n, ‖x n‖ ≤ C) ∧
      (∀ n, x (n+1) = A n (x n) + y (n+1)) ∧
      ∀ n, ‖x n‖ ≤ K * (weight r n k * ‖y k‖) := by
  have hyb (m : ℤ) : ‖y m‖ ≤ ‖y k‖ := by
    by_cases hm : m = k
    · rw [hm]
    · rw [hy m hm, norm_zero]
      exact norm_nonneg _
  obtain ⟨x,hx,he⟩ := h.onto y ⟨_,hyb⟩
  refine ⟨x,hx,he,fun n => (hw n).localBound hr he hx (fun m => ?_)⟩
  by_cases hm : m = k
  · rw [hm]
  · rw [hy m hm, norm_zero, mul_zero]
    exact mul_nonneg (weight_pos _ _ _).le (norm_nonneg _)

end Locality

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : ℤ → E →L[ℝ] E} {C K : ℝ}

private lemma difference_map (hA : ∀ n, ‖A n‖ ≤ C) :
    ∃ D : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E), ‖D‖ ≤ 1 + C ∧
      ∀ (x : ℤ →ᵇ E) (n : ℤ), D x (n+1) = x (n+1) - A n (x n) := by
  let d (x : ℤ →ᵇ E) (n : ℤ) := x n - A (n-1) (x (n-1))
  have hd (x : ℤ →ᵇ E) (n : ℤ) : ‖d x n‖ ≤ (1 + C) * ‖x‖ := by
    rw [add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (x.norm_coe_le_norm _)
      ((A _).le_of_opNorm_le_of_le (hA _) (x.norm_coe_le_norm _)))
  let L : (ℤ →ᵇ E) →ₗ[ℝ] (ℤ →ᵇ E) :=
    { toFun := fun x => ofNormedAddCommGroupDiscrete (d x) _ (hd x)
      map_add' := by
        intro x y
        ext n
        change d (x + y) n = d x n + d y n
        simp only [d, add_apply, map_add]
        abel
      map_smul' := by
        intro c x
        ext n
        change d (c • x) n = c • d x n
        simp only [d, smul_apply, map_smul, smul_sub] }
  have hl (x : ℤ →ᵇ E) : ‖L x‖ ≤ (1 + C) * ‖x‖ := norm_le_of_nonempty.mpr (hd x)
  have hc := (norm_nonneg _).trans (hA 0)
  refine ⟨L.mkContinuous _ hl, ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg zero_le_one hc) hl, ?_⟩
  intro x n
  change d x (n+1) = _
  simp [d]

/-- For a uniformly bounded sequence of matrices the solution operator
is a topological linear equivalence, with an explicit formula for its inverse. -/
theorem HasInverse.equiv (h : HasInverse A (fun _ => 1) K) (hA : ∀ n, ‖A n‖ ≤ C) :
    ∃ S : (ℤ →ᵇ E) ≃L[ℝ] (ℤ →ᵇ E), ‖S.toContinuousLinearMap‖ ≤ K ∧
      ‖S.symm.toContinuousLinearMap‖ ≤ 1 + C ∧
      (∀ (y : ℤ →ᵇ E) (n : ℤ), S y (n+1) = A n (S y n) + y (n+1)) ∧
      ∀ (x : ℤ →ᵇ E) (n : ℤ), S.symm x (n+1) = x (n+1) - A n (x n) := by
  obtain ⟨S,hs,hS⟩ := h.operator
  obtain ⟨D,hd,hD⟩ := difference_map hA
  have h₁ : Function.LeftInverse D S := by
    intro y
    ext n
    obtain ⟨k,rfl⟩ : ∃ k : ℤ, n = k + 1 := ⟨n-1, (sub_add_cancel n 1).symm⟩
    rw [hD,hS,add_sub_cancel_left]
  have h₂ : Function.RightInverse D S := by
    intro x
    apply h.unique_bcf (D x) _ _ (hS (D x))
    intro n
    rw [hD,add_sub_cancel]
  let e : (ℤ →ᵇ E) ≃ₗ[ℝ] (ℤ →ᵇ E) := LinearEquiv.mk S.toLinearMap D h₁ h₂
  exact ⟨ContinuousLinearEquiv.mk e S.continuous D.continuous,hs,hd,hS,hD⟩

end Equivalence

section FiniteEnclosures

open Kirchhoff.Mixed

/-- A tighter common rate can always be relaxed back to the certificate rate. -/
lemma Rows.Tested.mono {R : Rows} {γ τ : ℝ} (h : R.Tested γ) (hγ : γ ≤ τ) :
    R.Tested τ := fun n => ⟨(h n).1.trans hγ,(h n).2.trans hγ⟩

/-- The box data also give a direct operator bound for a single forward matrix. -/
lemma norm_fderiv_enclosed {R γ l m b c d σ : ℝ} {G : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : Bounds R γ l m b c d σ) (hG : Encloses R l m b c d σ G) (hz : ‖z‖ ≤ R) :
    ‖fderiv ℝ G z‖ ≤ max (m + b) (c + d) := by
  obtain ⟨A,hA,he⟩ := hG z hz
  rw [hA.fderiv]
  have ha : |(A (1,0)).1| ≤ m := by
    have hh := he.upper
    rwa [← abs_of_pos (h.lower_pos.trans_le he.lower), abs_mul, h.sign, one_mul] at hh
  have hu := (add_le_add ha he.right).trans (le_max_left (m+b) (c+d))
  have hv := (add_le_add he.left he.bottom).trans (le_max_right (m+b) (c+d))
  apply A.opNorm_le_bound ((add_nonneg h.upper_pos.le h.b_nonneg).trans (le_max_left _ _))
  intro p
  have hp := (Rows.components (p := p) (M := ‖p‖) zero_le_one).mp (one_mul _).le
  have ha' := Rows.act_ofMaps (fun _ => A) (fun _ => 0) 0 p
  change (Rows.ofMaps (fun _ => A) (fun _ => 0)).act 0 p = A p at ha'
  rw [← ha', ← one_mul ‖_‖, Rows.components zero_le_one]
  exact ⟨Rows.lower_row zero_le_one hp.1 hp.2 hu, Rows.lower_row zero_le_one hp.1 hp.2 hv⟩

/-- Uniform equivalences for a finite collection of boxes, on every bilateral
itinerary and at every sequence of points inside those boxes. -/
theorem equiv_finite_enclosures {ι : Type*} [Finite ι] {R γ : ℝ}
    {l m b c d σ : ι → ℝ} {G : ι → ℝ × ℝ → ℝ × ℝ}
    (h : ∀ i, Bounds R γ (l i) (m i) (b i) (c i) (d i) (σ i))
    (hG : ∀ i, Encloses R (l i) (m i) (b i) (c i) (d i) (σ i) (G i)) :
    ∃ C : ℝ, ∀ (i : ℤ → ι) (z : ℤ → ℝ × ℝ), (∀ n, ‖z n‖ ≤ R) →
      ∃ S : (ℤ →ᵇ ℝ × ℝ) ≃L[ℝ] (ℤ →ᵇ ℝ × ℝ),
        ‖S.toContinuousLinearMap‖ ≤ 1 / (1 - γ) ∧
        ‖S.symm.toContinuousLinearMap‖ ≤ 1 + C ∧
        (∀ (y : ℤ →ᵇ ℝ × ℝ) (n : ℤ),
          S y (n+1) = fderiv ℝ (G (i n)) (z n) (S y n) + y (n+1)) ∧
        ∀ (x : ℤ →ᵇ ℝ × ℝ) (n : ℤ),
          S.symm x (n+1) = x (n+1) - fderiv ℝ (G (i n)) (z n) (x n) := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun j => max (m j + b j) (c j + d j))).bddAbove
  refine ⟨C, fun i z hz => ?_⟩
  have hi := inverse_of_enclosures_one (fun n => h (i n)) (fun n => hG (i n)) hz
  exact hi.equiv fun n =>
    (norm_fderiv_enclosed (h (i n)) (hG (i n)) (hz n)).trans (hC (Set.mem_range_self (i n)))

end FiniteEnclosures
end Kirchhoff.Bilateral
