module

public import Damping.LocalMotion
public import Damping.LocalLinear

@[expose] public section

/-!
# Uniqueness of the graph-space motion on bounded spectral sets

All equalities of representatives below are made at one time at a time.
No common exceptional set for the initial graph-space solution is required.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Local.Motion

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {c : ℝ → ℝ}
  {a b N M : ℝ} {u v w z : ℝ → Y → E}

omit [InnerProductSpace ℝ E] in
/-- Conversion from a pointwise comparison with two summands to a norm
estimate with the product norm on the right. -/
private theorem norm_le_pair {K : ℝ} (hK : 0 ≤ K) (A U V : Lp E 2 ν)
    (h : ∀ᵐ y ∂ν, ‖A y‖ ≤ K * (‖U y‖ + ‖V y‖)) :
    ‖A‖ ≤ 2 * K * ‖(U, V)‖ := by
  let f := (Lp.memLp U).norm.toLp _
  let g := (Lp.memLp V).norm.toLp _
  have hf : ⇑f =ᵐ[ν] (fun y => ‖U y‖) := MemLp.coeFn_toLp _
  have hg : ⇑g =ᵐ[ν] (fun y => ‖V y‖) := MemLp.coeFn_toLp _
  have hnf : ‖f‖ = ‖U‖ := Lp.norm_eq_norm_of_ae_eq (hf.mono fun y hy => by
    rw [hy, Real.norm_of_nonneg (norm_nonneg _)])
  have hng : ‖g‖ = ‖V‖ := Lp.norm_eq_norm_of_ae_eq (hg.mono fun y hy => by
    rw [hy, Real.norm_of_nonneg (norm_nonneg _)])
  calc
    _ ≤ K * ‖f + g‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [h, hf, hg, Lp.coeFn_add f g] with y h1 h2 h3 h4
      simp only [h4, Pi.add_apply, h2, h3, Real.norm_of_nonneg
        (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact h1
    _ ≤ K * (‖f‖ + ‖g‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hK
    _ ≤ _ := by
      rw [hnf, hng]
      linarith only [mul_le_mul_of_nonneg_left (norm_fst_le (U,V)) hK,
        mul_le_mul_of_nonneg_left (norm_snd_le (U,V)) hK]

theorem minusQuarter_properties {r : ℝ} (hr : 0 ≤ r) :
    0 < minusQuarter r ∧ minusQuarter r ≤ 1 ∧
    Real.sqrt (1 + r) * minusQuarter r = 1 := by
  have hs : 1 ≤ Real.sqrt (1 + r) :=
    Real.le_sqrt_of_sq_le (by rw [one_pow]; exact le_add_of_nonneg_right hr)
  have hp := zero_lt_one.trans_le hs
  exact ⟨inv_pos.mpr hp, inv_le_one_of_one_le₀ hs, mul_inv_cancel₀ hp.ne'⟩

private def rate (N M : ℝ) := Real.sqrt (1 + N) + N ^ 2 * M + 2 * N

private theorem bound {r d C : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hr : 0 ≤ r) (hrN : r ≤ N) (hd : 0 ≤ d) (hdN : d ≤ N) (hC : ‖C‖ ≤ M)
    (x z : E) :
    ‖z‖ ≤ rate N M * (‖x‖ + ‖minusQuarter r • z‖) ∧
    ‖minusQuarter r • acc r d C x z‖ ≤ rate N M * (‖x‖ + ‖minusQuarter r • z‖) := by
  obtain ⟨hp, hp1, he⟩ := minusQuarter_properties hr
  have hS := Real.sqrt_nonneg (1 + N)
  have hM' : 0 ≤ N ^ 2 * M := by positivity
  constructor
  · calc
      _ = Real.sqrt (1 + r) * ‖minusQuarter r • z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hp.le, ← mul_assoc, he, one_mul]
      _ ≤ _ := mul_le_mul
        ((Real.sqrt_le_sqrt (add_le_add_right hrN _)).trans
          ((le_add_of_nonneg_right hM').trans (le_add_of_nonneg_right (by positivity))))
        (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
        (by positivity)
  · have hd' : ‖minusQuarter r • (-(r * C)) • (r • x)‖ ≤ N ^ 2 * M * ‖x‖ := by
      simp only [norm_smul, Real.norm_of_nonneg hp.le, norm_neg, norm_mul,
        Real.norm_of_nonneg hr]
      calc
        _ ≤ 1 * (N * M * (N * ‖x‖)) := by gcongr
        _ = _ := by ring
    have hv : ‖minusQuarter r • (2 * d) • z‖ ≤ 2 * N * ‖minusQuarter r • z‖ := by
      rw [smul_comm (minusQuarter r) (2 * d), norm_smul,
        Real.norm_of_nonneg (mul_nonneg zero_le_two hd)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdN zero_le_two)
        (norm_nonneg _)
    rw [acc, smul_sub, mul_add (rate N M)]
    apply (norm_sub_le _ _).trans
    exact add_le_add
      (hd'.trans (mul_le_mul_of_nonneg_right (by unfold rate; linarith) (norm_nonneg _)))
      (hv.trans (mul_le_mul_of_nonneg_right (by unfold rate; linarith) (norm_nonneg _)))

/-- On a bounded spectral slice, vanishing initial conditions imply
vanishing on the entire closed interval. -/
theorem zero (h : Motion ν ω g c (Icc a b) u v) (hab : a ≤ b)
    (hN : 0 ≤ N) (hs : ∀ᵐ y ∂ν, ω y ∈ Icc 0 N ∧ g y ∈ Icc 0 N)
    (hc : ContinuousOn c (Icc a b))
    (hu₀ : ∀ᵐ y ∂ν, u a y = 0) (hv₀ : ∀ᵐ y ∂ν, v a y = 0) :
    ∀ t ∈ Icc a b, ∀ᵐ y ∂ν, u t y = 0 ∧ v t y = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM₀ := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hK : 0 ≤ rate N M := by unfold rate; positivity
  obtain ⟨U, D, V, A, H⟩ := h
  let F := fun t => (U t, V t)
  let dF := fun t => (D t, A t)
  have hder (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt F (dF t) (Icc a b) t :=
    (H t ht).1.prodMk (H t ht).2.1
  have hstart : F a = 0 := by
    obtain ⟨_, _, hU, _, hV, _⟩ := H a ⟨le_rfl, hab⟩
    apply Prod.ext
    · change U a = 0
      apply Lp.ext
      filter_upwards [hu₀, hU, Lp.coeFn_zero E 2 ν] with y h1 h2 h3
      simp only [h2, h1, h3, Pi.zero_apply]
    · change V a = 0
      apply Lp.ext
      filter_upwards [hv₀, hV, Lp.coeFn_zero E 2 ν] with y h1 h2 h3
      simp only [h2, h1, smul_zero, h3, Pi.zero_apply]
  have hb (t : ℝ) (ht : t ∈ Ico a b) : ‖dF t‖ ≤ 2 * rate N M * ‖F t‖ := by
    have ht' := Ico_subset_Icc_self ht
    obtain ⟨_, _, hU, hD, hV, hA⟩ := H t ht'
    have hy : ∀ᵐ y ∂ν, ‖D t y‖ ≤ rate N M * (‖U t y‖ + ‖V t y‖) ∧
        ‖A t y‖ ≤ rate N M * (‖U t y‖ + ‖V t y‖) := by
      filter_upwards [hs, hU, hD, hV, hA] with y hs' h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      exact bound hN hM₀ hs'.1.1 hs'.1.2 hs'.2.1 hs'.2.2 (hM t ht') _ _
    rw [show dF t = (D t, A t) from rfl, Prod.norm_def]
    exact max_le (norm_le_pair hK _ _ _ (hy.mono fun _ hy' => hy'.1))
      (norm_le_pair hK _ _ _ (hy.mono fun _ hy' => hy'.2))
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (HasDerivWithinAt.continuousOn hder)
    (fun t ht => right_deriv (hder t (Ico_subset_Icc_self ht)) ht) hstart hb
  intro t ht
  obtain ⟨_, _, hU, _, hV, _⟩ := H t ht
  have hUz : U t = 0 := congrArg Prod.fst (hzero t ht)
  have hVz : V t = 0 := congrArg Prod.snd (hzero t ht)
  rw [hUz] at hU
  rw [hVz] at hV
  filter_upwards [hs, hU, hV, Lp.coeFn_zero E 2 ν] with y hs' h1 h2 h3
  simp only [h3, Pi.zero_apply] at h1 h2
  exact ⟨h1.symm, (smul_eq_zero.mp h2.symm).resolve_left
    (minusQuarter_properties hs'.1.1).1.ne'⟩

/-- Bounded spectral cutoffs of two motions agree at every time. -/
theorem unique (h : Motion ν ω g c (Icc a b) u v) (h' : Motion ν ω g c (Icc a b) w z)
    (hab : a ≤ b) (hN : 0 ≤ N)
    (hs : ∀ᵐ y ∂ν, ω y ∈ Icc 0 N ∧ g y ∈ Icc 0 N)
    (hc : ContinuousOn c (Icc a b))
    (hu₀ : u a =ᵐ[ν] w a) (hv₀ : v a =ᵐ[ν] z a) :
    ∀ t ∈ Icc a b, u t =ᵐ[ν] w t ∧ v t =ᵐ[ν] z t := by
  have H := (h.sub h').zero hab hN hs hc
    (hu₀.mono fun _ hy => sub_eq_zero.mpr hy) (hv₀.mono fun _ hy => sub_eq_zero.mpr hy)
  intro t ht
  exact ⟨(H t ht).mono fun _ hy => sub_eq_zero.mp hy.1,
    (H t ht).mono fun _ hy => sub_eq_zero.mp hy.2⟩

end Damping.Local.Motion
