module

public import Kirchhoff.Dynamics.LinearInverse
public import Kirchhoff.Slow.Stable
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Instances.Int
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
open Filter Topology Metric BoundedContinuousFunction
open scoped ContDiff
namespace Kirchhoff.Slow.Persistence

/-!
# Smooth recurrence equations on bilateral paths

Evaluate a finite family of smooth maps at the same parameter and each
coordinate of a bounded sequence. The derivative acts coordinatewise and
the recurrence is obtained by a fixed shift.
-/

universe u v w

section Substitution

open Stable

variable {ι : Type w} [TopologicalSpace ι] [DiscreteTopology ι]
  {U : Type u} {V : Type (max u v)}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def diagonalCLM : (ι →ᵇ (U →L[ℝ] V)) →L[ℝ] (ι →ᵇ U) →L[ℝ] (ι →ᵇ V) where
  toFun := diagonal
  map_add' := by
    intro a b
    ext z i
    rfl
  map_smul' := by
    intro c a
    ext z i
    rfl
  cont := continuous_diagonal

variable [ProperSpace U]


private theorem smooth_lift_nat (n : ℕ) :
    ∀ {Y : Type (max u v)} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {F : U → Y} (hF : ContDiff ℝ ∞ F),
      ContDiff ℝ n (lift (ι := ι) hF.continuous) := by
  induction n with
  | zero =>
    intro Y _ _ F hF
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_lift hF.continuous
  | succ n ih =>
    intro Y _ _ F hF
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    have h1 : ContDiff ℝ 1 F := hF.of_le (by simp)
    have hd := (contDiff_infty_iff_fderiv.mp hF).2
    refine ⟨_, diagonalCLM.contDiff.comp (ih hd), ?_⟩
    exact hasFDerivAt_lift h1

/-- Smooth pointwise substitution on bounded paths. -/
theorem smooth_lift {F : U → V} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (lift (ι := ι) hF.continuous) :=
  contDiff_infty.mpr (fun n => smooth_lift_nat n hF)

end Substitution


section Recurrence
variable {I : Type v} [Fintype I] {E P : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]

def common : (P × (ℤ →ᵇ E)) →L[ℝ] (ℤ →ᵇ (P × E)) :=
  LinearMap.mkContinuous {
    toFun := fun p => ofNormedAddCommGroupDiscrete (fun n => (p.1,p.2 n)) ‖p‖ fun n =>
      max_le (norm_fst_le p) ((p.2.norm_coe_le_norm n).trans (norm_snd_le p))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  } 1 (by
    intro p
    rw [one_mul]
    exact BoundedContinuousFunction.norm_le_of_nonempty.mpr fun n =>
      max_le (norm_fst_le p) ((p.2.norm_coe_le_norm n).trans (norm_snd_le p)))

def select (c : ℤ → I) : (ℤ →ᵇ (I → E)) →L[ℝ] (ℤ →ᵇ E) :=
  LinearMap.mkContinuous {
    toFun := fun y => ofNormedAddCommGroupDiscrete (fun n => y (n-1) (c (n-1))) ‖y‖ fun n =>
      (norm_le_pi_norm (y (n-1)) (c (n-1))).trans (y.norm_coe_le_norm (n-1))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  } 1 (by
    intro y
    rw [one_mul]
    exact BoundedContinuousFunction.norm_le_of_nonempty.mpr fun n =>
      (norm_le_pi_norm (y (n-1)) (c (n-1))).trans (y.norm_coe_le_norm (n-1)))


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
variable (M : I → P × E → E) (hM : ∀ i, ContDiff ℝ ∞ (M i)) (c : ℤ → I)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
include hM in
theorem family : ContDiff ℝ ∞ (fun x i => M i x) := contDiff_pi.mpr hM

/-- The residual in row n is the incoming discrepancy from the preceding map. -/
def S (q : P × (ℤ →ᵇ E)) : ℤ →ᵇ E :=
  q.2 - select c (Stable.lift (family M hM).continuous (common q))

theorem S_apply (q : P × (ℤ →ᵇ E)) (n : ℤ) :
    S M hM c q n = q.2 n - M (c (n-1)) (q.1,q.2 (n-1)) := rfl

theorem contDiff_S : ContDiff ℝ ∞ (S M hM c) :=
  contDiff_snd.sub ((select c).contDiff.comp ((smooth_lift (family M hM)).comp common.contDiff))

theorem fderiv_S (q v : P × (ℤ →ᵇ E)) (n : ℤ) :
    fderiv ℝ (S M hM c) q v n = v.2 n -
      fderiv ℝ (M (c (n-1))) (q.1,q.2 (n-1)) (v.1,v.2 (n-1)) := by
  have h1 : ContDiff ℝ 1 (fun x i => M i x) := (family M hM).of_le (by simp)
  have h := hasFDerivAt_snd.sub ((select (E := E) c).hasFDerivAt.comp q
    ((Stable.hasFDerivAt_lift h1 (common q)).comp q (common (P := P) (E := E)).hasFDerivAt))
  have hd := fderiv_pi (x := (q.1,q.2 (n-1))) (φ := M)
    (fun i => (hM i).differentiable (by simp) _)
  have hde : fderiv ℝ (S M hM c) q = _ := h.fderiv
  rw [hde]
  change v.2 n - fderiv ℝ (fun x i => M i x) (q.1,q.2 (n-1)) (v.1,v.2 (n-1)) (c (n-1)) = _
  rw [hd]
  rfl

end Recurrence

section Decay

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def weight (r : ℝ) (j n : ℤ) : ℝ := Real.exp (-r * |(n:ℝ) - j|)

private theorem weight_pos (r : ℝ) (j n : ℤ) : 0 < weight r j n :=
  Real.exp_pos _

private theorem weight_bound {r : ℝ} (hr : 0 < r) (j n : ℤ) : weight r j n ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (abs_nonneg _))

private def weighted (r : ℝ) (hr : 0 < r) (j : ℤ) (z : ℤ →ᵇ E) : ℤ →ᵇ E :=
  ofNormedAddCommGroupDiscrete (fun n => weight r j n • z n) ‖z‖ fun n => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_bound hr j n)).trans
      (z.norm_coe_le_norm n)

private theorem weighted_norm {r : ℝ} (hr : 0 < r) (j : ℤ) (z : ℤ →ᵇ E) (n : ℤ) :
    weight r j n * ‖z n‖ ≤ ‖weighted r hr j z‖ := by
  have h : ‖weight r j n • z n‖ ≤ ‖weighted r hr j z‖ := norm_coe_le_norm (weighted r hr j z) n
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)] at h


private theorem weight_compare {r δ : ℝ} (hr : 0 < r) (hrδ : Real.exp r ≤ 1+δ) (j n m : ℤ)
    (h : |(m:ℝ) - n| ≤ 1) :
    weight r j n ≤ (1+δ) * weight r j m := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hrδ (weight_pos _ _ _).le)
  unfold weight
  rw [← Real.exp_add, Real.exp_le_exp]
  have ha := abs_sub_le (m:ℝ) n (j:ℝ)
  nlinarith [mul_le_mul_of_nonneg_left (ha.trans (add_le_add_left h _)) hr.le]

private theorem weight_diff {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hrδ : Real.exp r ≤ 1+δ) (j n : ℤ) :
    |weight r j (n+1) - weight r j n| ≤ δ * weight r j (n+1) := by
  have h1 := weight_compare hr hrδ j n (n+1) (by simp)
  have h2 := weight_compare hr hrδ j (n+1) n (by
    rw [abs_sub_comm]; simp)
  refine abs_le.mpr ⟨by linarith,?_⟩
  rcases le_total (weight r j n) (weight r j (n+1)) with h|h
  · linarith [mul_le_mul_of_nonneg_left h hδ.le]
  · exact (sub_nonpos.mpr h).trans (mul_nonneg hδ.le (weight_pos _ _ _).le)

variable {A : ℤ → E →L[ℝ] E} {G : (ℤ →ᵇ E) ≃L[ℝ] (ℤ →ᵇ E)}

private theorem residual_eq
    (hG : ∀ (b : ℤ →ᵇ E) (k : ℤ), G b (k+1) = A k (G b k) + b (k+1))
    (z : ℤ →ᵇ E) (n : ℤ) :
    (G.symm z) (n+1) = z (n+1) - A n (z n) := by
  have h := hG (G.symm z) n
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h, add_sub_cancel_left]


private theorem weighted_error {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hrδ : Real.exp r ≤ 1+δ)
    (hG : ∀ (b : ℤ →ᵇ E) (k : ℤ), G b (k+1) = A k (G b k) + b (k+1))
    (z : ℤ →ᵇ E) (j : ℤ) (d : ℝ)
    (h : ∀ n : ℤ, |((n+1:ℤ):ℝ)-j| < d → ‖z (n+1) - A n (z n)‖ ≤ δ * ‖z n‖) :
    ‖G.symm (weighted r hr j z)‖ ≤ 2*δ * ‖weighted r hr j z‖ +
      (1+δ) * Real.exp (-r*d) * ‖G.symm z‖ := by
  let w := weighted r hr j z
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro i
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, i = n+1 := ⟨i-1, by omega⟩
  have he : G.symm w (n+1) = (weight r j (n+1) - weight r j n) • z (n+1) +
      weight r j n • G.symm z (n+1) := by
    rw [residual_eq hG, residual_eq hG]
    change weight r j (n+1) • z (n+1) - A n (weight r j n • z n) = _
    rw [map_smul, sub_smul,smul_sub]
    abel
  change ‖G.symm w (n+1)‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖(weight r j (n+1) - weight r j n) • z (n+1)‖ ≤ δ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (weight_diff hr hδ hrδ j n) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_norm hr j z (n+1)) hδ.le
  have h₂ : ‖weight r j n • G.symm z (n+1)‖ ≤ δ * ‖w‖ +
      (1+δ) * Real.exp (-r*d) * ‖G.symm z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)]
    rcases lt_or_ge |((n+1:ℤ):ℝ)-j| d with hn|hn
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [residual_eq hG]
      refine (mul_le_mul_of_nonneg_left (h n hn) (weight_pos _ _ _).le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (weighted_norm hr j z n) hδ.le
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      have hW : weight r j (n+1) ≤ Real.exp (-r*d) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn (by linarith))
      have hN := (weight_compare hr hrδ j n (n+1) (by simp)).trans
        (mul_le_mul_of_nonneg_left hW (by positivity))
      exact mul_le_mul hN ((G.symm z).norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  exact (add_le_add h₁ h₂).trans (le_of_eq (by change _ = 2*δ * ‖w‖ + _; ring))


/-- Exponential locality from the ordinary bounded inverse. There is no
assumption on the recurrence outside the specified window. -/
theorem decay_window
    (hG : ∀ (b : ℤ →ᵇ E) (k : ℤ), G b (k+1) = A k (G b k) + b (k+1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ (z : ℤ →ᵇ E) (j : ℤ) (d : ℝ),
      (∀ n : ℤ, |((n+1:ℤ):ℝ)-j| < d → ‖z (n+1) - A n (z n)‖ ≤ δ * ‖z n‖) →
      ‖z j‖ ≤ K * ‖z‖ * Real.exp (-r*d) := by
  let B := ‖G.toContinuousLinearMap‖ + 1
  have hB : 0 < B := by unfold B; positivity
  let δ := 1 / (4*B)
  have hδ : 0 < δ := by unfold δ; positivity
  have hBδ : B * (2*δ) = 1/2 := by
    dsimp [δ]
    field_simp
    ring
  obtain ⟨a,ha,h⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := (0:ℝ))) δ hδ
  let r := a/2
  have hr : 0 < r := half_pos ha
  have hrδ : Real.exp r ≤ 1+δ := by
    have h' := h (x := r) (by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; exact half_lt_self ha)
    rw [Real.dist_eq, Real.exp_zero, abs_lt] at h'
    linarith [h'.2]
  refine ⟨δ, hδ, r, hr, 2*B*(1+δ)*‖G.symm.toContinuousLinearMap‖, by positivity, ?_⟩
  intro z j d hgood
  let w := weighted r hr j z
  have hw : ‖w‖ ≤ B * ‖G.symm w‖ := by
    have hw' := G.toContinuousLinearMap.le_opNorm (G.symm w)
    change ‖G (G.symm w)‖ ≤ _ at hw'
    rw [ContinuousLinearEquiv.apply_symm_apply] at hw'
    exact hw'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))
  have h' := hw.trans (mul_le_mul_of_nonneg_left
    (weighted_error hr hδ hrδ hG z j d hgood) hB.le)
  rw [mul_add, ← mul_assoc B (2*δ), hBδ] at h'
  have hres : ‖G.symm z‖ ≤ ‖G.symm.toContinuousLinearMap‖ * ‖z‖ :=
    G.symm.toContinuousLinearMap.le_opNorm z
  calc
    ‖z j‖ ≤ ‖w‖ := by
      simpa [weight] using weighted_norm hr j z j
    _ ≤ 2*B*(1+δ)*Real.exp (-r*d)*‖G.symm z‖ := by
      dsimp [w] at *
      linarith
    _ ≤ 2*B*(1+δ)*Real.exp (-r*d)*(‖G.symm.toContinuousLinearMap‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left hres (by positivity)
    _ = _ := by ring


/-- Residual supported at a single row, apart from a uniformly small
Lipschitz remainder. -/
theorem decay_single
    (hG : ∀ (b : ℤ →ᵇ E) (k : ℤ), G b (k+1) = A k (G b k) + b (k+1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧ ∀ (k : ℤ) (z : ℤ →ᵇ E),
      (∀ n : ℤ, n+1 ≠ k → ‖z (n+1)-A n (z n)‖ ≤ δ * ‖z n‖) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℤ, ‖z n‖ ≤ K * Real.exp (-r * |(n:ℝ)-k|) := by
  obtain ⟨δ,hδ,r,hr,K,hK,h⟩ := decay_window hG
  refine ⟨δ,hδ,r,hr,?_⟩
  intro k z hg
  refine ⟨K * ‖z‖, by positivity, fun n => h z n _ ?_⟩
  intro i hi
  apply hg i
  intro he
  rw [he, abs_sub_comm] at hi
  exact lt_irrefl _ hi

/-- Exponential decay on either coincident tail. Only the rows in that
tail are constrained. -/
theorem decay_tails
    (hG : ∀ (b : ℤ →ᵇ E) (k : ℤ), G b (k+1) = A k (G b k) + b (k+1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℤ) (z : ℤ →ᵇ E),
      ((∀ n : ℤ, k ≤ n → ‖z (n+1)-A n (z n)‖ ≤ δ * ‖z n‖) →
        ∀ n : ℤ, k ≤ n → ‖z n‖ ≤ K * ‖z‖ * Real.exp (-r * ((n:ℝ)-k))) ∧
      ((∀ n : ℤ, n < k → ‖z (n+1)-A n (z n)‖ ≤ δ * ‖z n‖) →
        ∀ n : ℤ, n ≤ k → ‖z n‖ ≤ K * ‖z‖ * Real.exp (-r * ((k:ℝ)-n))) := by
  obtain ⟨δ,hδ,r,hr,K,hK,h⟩ := decay_window hG
  refine ⟨δ,hδ,r,hr,K,hK,?_⟩
  intro k z
  constructor
  · intro hg n _
    apply h
    intro i hi
    have hi' : (k:ℝ) < ((i+1:ℤ):ℝ) := by linarith [(abs_lt.mp hi).1]
    have : k < i+1 := by exact_mod_cast hi'
    exact hg i (by omega)
  · intro hg n _
    apply h
    intro i hi
    have hi' : ((i+1:ℤ):ℝ) < (k:ℝ) := by linarith [(abs_lt.mp hi).2]
    have : i+1 < k := by exact_mod_cast hi'
    exact hg i (by omega)
end Decay

section Parameters

variable {I : Type v} [Fintype I] {E P : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
  {M : I → P × E → E} {c d : ℤ → I} {p : P} {f g : P → (ℤ →ᵇ E)}
  {A : ℤ → E →L[ℝ] E} {K : ℝ}

private theorem derivative_bound (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,f p n) (0,v) = A n v) :
    ∃ B, ∀ n, ‖A n‖ ≤ B := by
  have hD : Continuous (fun x i => fderiv ℝ (M i) x) :=
    continuous_pi (fun i => (hM i).continuous_fderiv (by simp))
  let R := max ‖p‖ ‖f p‖
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : P × E) R).exists_bound_of_continuousOn
    hD.continuousOn
  have hn : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp [R,le_max_iff]))
  refine ⟨B, fun n => (A n).opNorm_le_bound hn ?_⟩
  intro v
  have hmem : (p,f p n) ∈ closedBall (0 : P × E) R := by
    rw [mem_closedBall, dist_zero_right,Prod.norm_def]
    exact max_le_max le_rfl ((f p).norm_coe_le_norm n)
  have hbd : ‖fderiv ℝ (M (c n)) (p,f p n)‖ ≤ B :=
    (norm_le_pi_norm (fun i => fderiv ℝ (M i) (p,f p n)) (c n)).trans (hB _ hmem)
  rw [← hA]
  refine ((fderiv ℝ (M (c n)) (p,f p n)).le_opNorm_of_le ?_).trans
    (mul_le_mul_of_nonneg_right hbd (norm_nonneg v))
  simp [Prod.norm_def]


private theorem derivative_radius (hM : ∀ i, ContDiff ℝ ∞ (M i)) (R : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ i : I, ∀ x : P × E, ‖x‖ ≤ R →
      ∀ y ∈ ball x η, ‖fderiv ℝ (M i) y - fderiv ℝ (M i) x‖ ≤ δ := by
  have h : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i : I, ∀ x : P × E, ‖x‖ ≤ R →
      ∀ y ∈ ball x η, ‖fderiv ℝ (M i) y - fderiv ℝ (M i) x‖ ≤ δ := by
    apply eventually_all.mpr
    intro i
    obtain ⟨a,ha,hr⟩ := Stable.uniform_radius
      ((hM i).continuous_fderiv (by simp)) R hδ
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht x hx y hy
    exact hr x hx y ((mem_ball.mp hy).trans ht.2)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and h).exists

private theorem difference_estimate (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (hfR : ∀ᶠ q in 𝓝 p, ∀ n, f q (n+1) = M (c n) (q, f q n))
    (hgR : ∀ᶠ q in 𝓝 p, ∀ n, g q (n+1) = M (d n) (q, g q n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,f p n) (0,v) = A n v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ᶠ q in 𝓝 p, ∀ n, c n = d n → ‖f p n - g p n‖ < η →
      ‖(f q - g q) (n+1) - A n ((f q - g q) n)‖ ≤ δ * ‖(f q - g q) n‖ := by
  obtain ⟨a,ha,hr⟩ := derivative_radius hM (max ‖p‖ ‖f p‖) hδ
  refine ⟨a/2, half_pos ha, ?_⟩
  filter_upwards [hfR,hgR,ball_mem_nhds p ha,
    hf.tendsto.eventually (ball_mem_nhds _ ha),
    hg.tendsto.eventually (ball_mem_nhds _ (half_pos ha))] with q hF hG hq hqF hqG
  intro n hcd hfg
  have haF : (q, f q n) ∈ ball (p,f p n) a := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hq ((dist_coe_le_dist n).trans_lt hqF)
  have haG : (q, g q n) ∈ ball (p,f p n) a := by
    rw [mem_ball,Prod.dist_eq]
    refine max_lt hq ((dist_triangle _ (g p n) _).trans_lt ?_)
    have h₁ : dist (g q n) (g p n) < a/2 := (dist_coe_le_dist n).trans_lt hqG
    have h₂ : dist (g p n) (f p n) < a/2 := by rwa [dist_comm, dist_eq_norm]
    linarith
  have hp : ‖(p,f p n)‖ ≤ max ‖p‖ ‖f p‖ :=
    max_le_max le_rfl ((f p).norm_coe_le_norm n)
  have h := (convex_ball (p,f p n) a).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => (hM (c n)).differentiable (by simp) y) (hr _ _ hp) haG haF
  have he : (q,f q n) - (q,g q n) = (0,(f q - g q) n) := by
    ext <;> simp
  rw [he, hA, hcd, ← hG, ← hcd, ← hF] at h
  simpa [Prod.norm_def] using h


private theorem parameter_control (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (hfR : ∀ᶠ q in 𝓝 p, ∀ n, f q (n+1) = M (c n) (q, f q n))
    (hgR : ∀ᶠ q in 𝓝 p, ∀ n, g q (n+1) = M (d n) (q, g q n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,f p n) (0,v) = A n v)
    (hi : Bilateral.HasInverse A (fun _ => 1) K) :
    ∃ η > 0, ∃ r > 0, ∃ C ≥ 0, ∀ᶠ q in 𝓝 p, ∀ k : ℤ,
      ((∀ i, k ≤ i → c i = d i ∧ ‖f p i - g p i‖ < η) →
        ∀ n : ℤ, k ≤ n → ‖f q n - g q n‖ ≤ C * Real.exp (-r * ((n:ℝ)-k))) ∧
      ((∀ i, i < k → c i = d i ∧ ‖f p i - g p i‖ < η) →
        ∀ n : ℤ, n ≤ k → ‖f q n - g q n‖ ≤ C * Real.exp (-r * ((k:ℝ)-n))) := by
  obtain ⟨B,hB⟩ := derivative_bound hM hA
  obtain ⟨G, _, _, hG, _⟩ := hi.equiv hB
  obtain ⟨δ,hδ,r,hr,D,hD,hd⟩ := decay_tails hG
  obtain ⟨η,hη,he⟩ := difference_estimate hM hf hg hfR hgR hA hδ
  let L := ‖f p - g p‖ + 1
  have hb : ∀ᶠ q in 𝓝 p, ‖f q - g q‖ < L :=
    (hf.sub hg).norm.eventually_lt continuousAt_const (lt_add_one _)
  refine ⟨η,hη,r,hr,D*L,mul_nonneg hD (by unfold L; positivity),?_⟩
  filter_upwards [he,hb] with q hq hL
  intro k
  have hle := mul_le_mul_of_nonneg_left hL.le hD
  obtain ⟨h₁,h₂⟩ := hd k (f q - g q)
  constructor
  · intro h n hn
    exact (h₁ (fun i hi => hq i (h i hi).1 (h i hi).2) n hn).trans
      (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
  · intro h n hn
    exact (h₂ (fun i hi => hq i (h i hi).1 (h i hi).2) n hn).trans
      (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)


/-- A continued connection still converges exponentially on the right
tail, uniformly for all parameters sufficiently close to the reference. -/
theorem right_decay (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (hfR : ∀ᶠ q in 𝓝 p, ∀ n, f q (n+1) = M (c n) (q, f q n))
    (hgR : ∀ᶠ q in 𝓝 p, ∀ n, g q (n+1) = M (d n) (q, g q n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,f p n) (0,v) = A n v)
    (hi : Bilateral.HasInverse A (fun _ => 1) K)
    (hc : ∀ᶠ n in atTop, c n = d n)
    (ht : Tendsto (fun n => f p n - g p n) atTop (𝓝 0)) :
    ∃ k : ℤ, ∃ r > 0, ∃ C ≥ 0, ∀ᶠ q in 𝓝 p,
      ∀ n : ℤ, k ≤ n → ‖f q n - g q n‖ ≤ C * Real.exp (-r * ((n:ℝ)-k)) := by
  obtain ⟨η,hη,r,hr,C,hC,h⟩ := parameter_control hM hf hg hfR hgR hA hi
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (hc.and (ht.norm.eventually (gt_mem_nhds (by simpa using hη : ‖(0:E)‖ < η))))
  refine ⟨k,r,hr,C,hC,?_⟩
  filter_upwards [h] with q hq
  exact (hq k).1 hk


/-- A continued connection still converges exponentially on the left
tail, uniformly for all parameters sufficiently close to the reference. -/
theorem left_decay (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (hfR : ∀ᶠ q in 𝓝 p, ∀ n, f q (n+1) = M (c n) (q, f q n))
    (hgR : ∀ᶠ q in 𝓝 p, ∀ n, g q (n+1) = M (d n) (q, g q n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,f p n) (0,v) = A n v)
    (hi : Bilateral.HasInverse A (fun _ => 1) K)
    (hc : ∀ᶠ n in atBot, c n = d n)
    (ht : Tendsto (fun n => f p n - g p n) atBot (𝓝 0)) :
    ∃ k : ℤ, ∃ r > 0, ∃ C ≥ 0, ∀ᶠ q in 𝓝 p,
      ∀ n : ℤ, n ≤ k → ‖f q n - g q n‖ ≤ C * Real.exp (-r * ((k:ℝ)-n)) := by
  obtain ⟨η,hη,r,hr,C,hC,h⟩ := parameter_control hM hf hg hfR hgR hA hi
  obtain ⟨k,hk⟩ := eventually_atBot.mp
    (hc.and (ht.norm.eventually (gt_mem_nhds (by simpa using hη : ‖(0:E)‖ < η))))
  refine ⟨k,r,hr,C,hC,?_⟩
  filter_upwards [h] with q hq
  exact (hq k).2 (fun i hi => hk i hi.le)

end Parameters

end Kirchhoff.Slow.Persistence
