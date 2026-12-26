module

public import Weights.InverseProjection
public import Weights.InverseContinue

@[expose] public section

/-!
# Exponential parameter estimates for the continued orbit

The compact parameter ball is common to both tails and to every
step. The derivative of the difference from the corresponding full
periodic mark has exponential decay, with half the rate at which
the orbit itself approaches the marks.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Modal Modal.Mark Cascade.Cut Cascade.UniformInverse
open Filter Metric BoundedContinuousFunction Real
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι}
    {p : Base ι} {μ C M d : ℝ}
    {f : Base ι → ℤ →ᵇ Coords r} {l u : Base ι → Coords r}

def markAt (l u : Base ι → Coords r) (n : ℤ) : Base ι → Coords r :=
  if n ≤ 0 then l else u

def tailAt (f : Base ι → ℤ →ᵇ Coords r) (l u : Base ι → Coords r)
    (n : ℤ) (q : Base ι) := f q n - markAt l u n q

structure TailControl (f : Base ι → ℤ →ᵇ Coords r) (l u : Base ι → Coords r)
    (p : Base ι) (d μ M : ℝ) : Prop where
  size : ∀ q ∈ closedBall p d, Geometric μ M (f q) (l q) (u q)
  ordinary : ∀ q ∈ closedBall p d, ∀ q' ∈ closedBall p d,
    ‖f q - f q'‖ ≤ M * ‖q-q'‖
  derivative : ∀ n, ∀ q ∈ closedBall p d,
    ‖fderiv ℝ (tailAt f l u n) q‖ ≤ M * exp (-μ * Profile.distance n)
  change : ∀ n, ∀ q ∈ closedBall p d, ∀ q' ∈ closedBall p d,
    ‖tailAt f l u n q - tailAt f l u n q'‖ ≤
      M * exp (-μ * Profile.distance n) * ‖q-q'‖


theorem geometric_weaken {x : ℤ →ᵇ Coords r} {v w : Coords r} {ν : ℝ}
    (h : Geometric ν C x v w) (hC : 0 ≤ C) (hM : C ≤ M) (hμ : μ ≤ ν) :
    Geometric μ M x v w := by
  have he (n : ℕ) : C * exp (-ν*n) ≤ M * exp (-μ*n) :=
    mul_le_mul hM (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hμ) (Nat.cast_nonneg _))) (exp_pos _).le (hC.trans hM)
  exact ⟨fun n => (h.past n).trans (he n),fun n => (h.future n).trans (he n)⟩

theorem TailControl.mono {d' μ' M' : ℝ} (h : TailControl f l u p d μ M)
    (hd : d' ≤ d) (hm : μ' ≤ μ) (hM : 0 ≤ M) (hM' : M ≤ M') :
    TailControl f l u p d' μ' M' := by
  have he (n : ℤ) : M * exp (-μ * Profile.distance n) ≤ M' * exp (-μ' * Profile.distance n) :=
    mul_le_mul hM' (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hm) (Profile.distance_nonneg _))) (exp_pos _).le (hM.trans hM')
  have sub := closedBall_subset_closedBall (x := p) hd
  exact ⟨fun q hq => geometric_weaken (h.size q (sub hq)) hM hM' hm,
    fun q hq q' hq' => (h.ordinary q (sub hq) q' (sub hq')).trans
      (mul_le_mul_of_nonneg_right hM' (norm_nonneg _)),
    fun n q hq => (h.derivative n q (sub hq)).trans (he n),
    fun n q hq q' hq' => (h.change n q (sub hq) q' (sub hq')).trans
      (mul_le_mul_of_nonneg_right (he n) (norm_nonneg _))⟩


theorem exponential_tail (hf : ContDiffAt ℝ 2 f p)
    (hl : ContDiffAt ℝ 2 l p) (hu : ContDiffAt ℝ 2 u p)
    (hμ : 0 < μ) (hC : 0 ≤ C)
    (hg : ∀ᶠ q in 𝓝 p, Geometric μ C (f q) (l q) (u q)) :
    ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ TailControl f l u p d (μ/2) M := by
  let θ (i : ℤ) := exp (-(μ/2) * Profile.distance i)
  have hθ (i : ℤ) : 0 < θ i := exp_pos _
  have hθ' (i : ℤ) : θ i ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Profile.distance_nonneg i))
  have he (i : ℤ) : θ i ^ 2 = exp (-μ * Profile.distance i) := by
    unfold θ
    rw [sq,← exp_add]
    congr 1
    ring
  let F (v : Base ι → Coords r) (q : Base ι) := f q - constPath (v q)
  have hs (v : Base ι → Coords r) (hv : ContDiffAt ℝ 2 v p) : ContDiffAt ℝ 2 (F v) p :=
    hf.sub ((constPath (F := Coords r)).contDiff.contDiffAt.comp p hv)
  have h₁ : ∀ᶠ q in 𝓝 p, ∀ i : ℤ, i ≤ 0 → ‖F l q i‖ ≤ C * θ i ^ 2 := by
    filter_upwards [hg] with q hq i hi
    rw [he]
    exact hq.left_profile_bound le_rfl hi
  have h₂ : ∀ᶠ q in 𝓝 p, ∀ i : ℤ, 0 < i → ‖F u q i‖ ≤ C * θ i ^ 2 := by
    filter_upwards [hg] with q hq i hi
    rw [he]
    exact hq.right_profile_bound le_rfl hi
  obtain ⟨r₁,A,hR₁,_,ha⟩ := projection (good := fun i => i ≤ 0) (hs l hl) hC hθ hθ' h₁
  obtain ⟨r₂,B,hR₂,_,hb⟩ := projection (good := fun i => 0 < i) (hs u hu) hC hθ hθ' h₂
  obtain ⟨H,V,hV,hf'⟩ := (show ContDiffAt ℝ 1 f p from hf.of_le (by decide)).exists_lipschitzOnWith
  have hVe : ∀ᶠ q in 𝓝 p, q ∈ V := hV
  have hAe : ∀ᶠ q in 𝓝 p, q ∈ closedBall p r₁ := Metric.closedBall_mem_nhds p hR₁
  have hBe : ∀ᶠ q in 𝓝 p, q ∈ closedBall p r₂ := Metric.closedBall_mem_nhds p hR₂
  obtain ⟨d,hd,hg'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hVe.and (hg.and (hAe.and hBe)))
  let D := max (max 1 C) (max (H:ℝ) (max A B))
  have hD : 0 < D := lt_max_of_lt_left (lt_max_of_lt_left one_pos)
  have hD₀ : C ≤ D := le_max_of_le_left (le_max_right ..)
  have hD₁ : A ≤ D := le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  have hD₂ : B ≤ D := le_max_of_le_right (le_max_of_le_right (le_max_right ..))
  have hD₃ : (H:ℝ) ≤ D := le_max_of_le_right (le_max_left ..)
  refine ⟨d,D,hd,hD,fun q hq => geometric_weaken (hg' hq).2.1 hC hD₀ (by linarith),?_,?_,?_⟩
  · intro q hq q' hq'
    have hz := hf'.dist_le_mul _ (hg' hq).1 _ (hg' hq').1
    rw [_root_.dist_eq_norm,_root_.dist_eq_norm] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right hD₃ (norm_nonneg _))
  · intro n q hq
    unfold tailAt markAt
    split
    next hn =>
      exact (ha n hn q (hg' hq).2.2.1).1.trans
        (mul_le_mul_of_nonneg_right hD₁ (hθ n).le)
    next hn =>
      exact (hb n (lt_of_not_ge hn) q (hg' hq).2.2.2).1.trans
        (mul_le_mul_of_nonneg_right hD₂ (hθ n).le)
  · intro n q hq q' hq'
    unfold tailAt markAt
    split
    next hn =>
      exact ((ha n hn q (hg' hq).2.2.1).2 q' (hg' hq').2.2.1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₁ (hθ n).le) (norm_nonneg _))
    next hn =>
      exact ((hb n (lt_of_not_ge hn) q (hg' hq).2.2.2).2 q' (hg' hq').2.2.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₂ (hθ n).le) (norm_nonneg _))

end Kirchhoff.Weights.Inverse
