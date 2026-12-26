module

public import Weights.GlobalLimitEnergy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Uniqueness with one finite frequency moment

Compare two trajectories in the energy norm with one inverse frequency
weight. This removes the extra frequency from the forcing term after
differentiation. In particular the comparison needs no second moment of
the given data.
-/

noncomputable section
namespace Kirchhoff.Weights.GlobalModes

open Set Filter
open scoped Topology

variable {a b M : ℕ → ℝ} {x v y w : ℝ → ℕ → ℝ} {t T : ℝ}

namespace Comparison

def gap (x y : ℝ → ℕ → ℝ) (t : ℝ) := stiffness x t - stiffness y t

def term (x v y w : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) :=
  ((v t n - w t n) ^ 2 + stiffness x t * (x t n - y t n) ^ 2) / freq n

def force (x v y w : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) :=
  rate x v t * ((x t n - y t n) ^ 2 / freq n) -
    2 * gap x y t * y t n * (v t n - w t n)

def error (x v y w : ℝ → ℕ → ℝ) (t : ℝ) :=
  ∑' n, term x v y w t n

theorem term_nonneg (x v y w : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) : 0 ≤ term x v y w t n := by
  have := stiffness_pos x t
  have := freq_pos n
  unfold term
  positivity

theorem term_controls (x v y w : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) :
    (x t n - y t n) ^ 2 / freq n ≤ term x v y w t n ∧
    (v t n - w t n) ^ 2 / freq n ≤ term x v y w t n := by
  constructor
  · exact div_le_div_of_nonneg_right
      ((le_mul_of_one_le_left (sq_nonneg _) (stiffness_ge x t)).trans
        (le_add_of_nonneg_left (sq_nonneg _))) (freq_pos n).le
  · exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (stiffness_pos x t).le (sq_nonneg _))) (freq_pos n).le

theorem dterm (hx : GlobalModes a b x v) (hy : GlobalModes a b y w)
    (H : Envelope T M x v) (ht : t ∈ Ioo 0 T) (n : ℕ) :
    HasDerivAt (fun s => term x v y w s n) (force x v y w t n) t := by
  have hv := ((hx.dv' ht.1 n).sub (hy.dv' ht.1 n)).fun_pow 2
  have hu := ((hx.dx' ht.1 n).sub (hy.dx' ht.1 n)).fun_pow 2
  apply ((hv.fun_add ((hx.stiffness_deriv H ht).fun_mul hu)).div_const (freq n)).congr_deriv
  simp only [force,gap,Pi.sub_apply]
  push_cast
  field_simp [freq_ne_zero]
  ring

section Bounds

variable (H : Envelope T M x v) (G : Envelope T M y w)
include H G

theorem term_bound (ht : t ∈ Icc 0 T) (n : ℕ) :
    ‖term x v y w t n‖ ≤ (4 + 4 * cap M) * M n := by
  have hu : (x t n - y t n)^2 ≤ 4 * M n := by
    linarith only [H.xsq ht n,G.xsq ht n,sq_nonneg (x t n + y t n)]
  have hv : (v t n - w t n)^2 ≤ 4 * M n := by
    linarith only [H.vsq ht n,G.vsq ht n,sq_nonneg (v t n + w t n)]
  have hp := mul_le_mul (H.stiffness_le ht) hu (sq_nonneg _) H.cap_pos.le
  rw [Real.norm_of_nonneg (term_nonneg _ _ _ _ _ _),term]
  refine (div_le_self (add_nonneg (sq_nonneg _) (mul_nonneg (stiffness_pos x t).le (sq_nonneg _)))
    (show 1 ≤ freq n from le_add_of_nonneg_left (Nat.cast_nonneg n))).trans ?_
  linarith only [hv,hp]

theorem term_summable (ht : t ∈ Icc 0 T) : Summable (term x v y w t) :=
  Summable.of_norm_bounded (H.summable.mul_left (4 + 4 * cap M)) (term_bound H G ht)

theorem gap_bound (ht : t ∈ Icc 0 T) : gap x y t ^ 2 ≤ cap M ^ 2 := by
  have hg : |gap x y t| ≤ cap M := by
    rw [abs_le,gap]
    constructor <;> linarith only [stiffness_ge x t,stiffness_ge y t,
      H.stiffness_le ht,G.stiffness_le ht]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hg 2

theorem force_bound (ht : t ∈ Icc 0 T) (n : ℕ) :
    ‖force x v y w t n‖ ≤ (cap M + 1) * term x v y w t n + gap x y t ^ 2 * M n := by
  have hn := freq_pos n
  obtain ⟨hu,hv⟩ := term_controls x v y w t n
  have hm : freq n * y t n ^ 2 ≤ M n :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hn.le).trans (G.le t ht n)
  have he : |2 * gap x y t * y t n * (v t n - w t n)| ≤
      (v t n - w t n) ^ 2 / freq n + gap x y t ^ 2 * (freq n * y t n ^ 2) := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith only
      [sq_nonneg ((v t n - w t n) + gap x y t * freq n * y t n),
        sq_nonneg ((v t n - w t n) - gap x y t * freq n * y t n)]
  rw [Real.norm_eq_abs,force]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (div_nonneg (sq_nonneg _) hn.le),add_mul,one_mul,add_assoc]
  exact add_le_add (mul_le_mul (H.rate_le ht) hu (by positivity) H.cap_pos.le)
    (he.trans (add_le_add hv (mul_le_mul_of_nonneg_left hm (sq_nonneg _))))

theorem force_majorant (ht : t ∈ Icc 0 T) (n : ℕ) :
    ‖force x v y w t n‖ ≤ ((cap M + 1) * (4 + 4 * cap M) + cap M ^ 2) * M n := by
  have h := term_bound H G ht n
  rw [Real.norm_of_nonneg (term_nonneg _ _ _ _ _ _)] at h
  refine (force_bound H G ht n).trans ?_
  rw [add_mul _ (cap M ^ 2), mul_assoc (cap M + 1)]
  exact add_le_add (mul_le_mul_of_nonneg_left h (add_nonneg H.cap_pos.le zero_le_one))
    (mul_le_mul_of_nonneg_right (gap_bound H G ht) (H.nonneg n))

/-- Weighted Cauchy inequality written as a sum of completed squares.
The factor 4 controls the sum of the two displacements. -/
theorem gap_sq (ht : t ∈ Icc 0 T) :
    gap x y t ^ 2 ≤ (4 * cap M) * error x v y w t := by
  let K := 4 * cap M
  let d := gap x y t
  have hk : 0 < K := mul_pos (by norm_num) H.cap_pos
  have hgap : (∑' n, (x t n ^ 2 - y t n ^ 2)) = d := by
    rw [(H.sum_xsq ht).tsum_sub (G.sum_xsq ht)]
    unfold d gap stiffness modalStrain
    ring
  have hpoint (n : ℕ) :
      2 * K * d * (x t n ^ 2 - y t n ^ 2) ≤
      K^2 * term x v y w t n + (4 * d^2) * M n := by
    have hf := freq_pos n
    have hu : freq n * (x t n + y t n)^2 ≤ 4 * M n := by
      linarith only [H.le t ht n,G.le t ht n,
        mul_nonneg hf.le (sq_nonneg (x t n - y t n)),
        mul_nonneg hf.le (sq_nonneg (v t n)),mul_nonneg hf.le (sq_nonneg (w t n))]
    calc
      _ ≤ K^2 * ((x t n - y t n)^2 / freq n) + d^2 * (freq n * (x t n + y t n)^2) := by
        field_simp
        linarith only [sq_nonneg (K * (x t n - y t n) - d * freq n * (x t n + y t n))]
      _ ≤ _ := by
        rw [show 4*d^2*M n = d^2*(4*M n) by ring]
        exact add_le_add (mul_le_mul_of_nonneg_left (term_controls x v y w t n).1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  have hterm := (term_summable H G ht).mul_left (K^2)
  have hm := H.summable.mul_left (4 * d^2)
  have hs := (((H.sum_xsq ht).sub (G.sum_xsq ht)).mul_left (2*K*d)).tsum_le_tsum
    hpoint (hterm.add hm)
  rw [hterm.tsum_add hm, tsum_mul_left, hgap, tsum_mul_left, tsum_mul_left] at hs
  have hdl := mul_le_mul_of_nonneg_left (sum_le_cap M) (sq_nonneg d)
  change d^2 ≤ K * (∑' n, term x v y w t n)
  apply le_of_mul_le_mul_left _ hk
  unfold K at *
  linarith only [hs,hdl]

/-- The full comparison energy is differentiable in the interior. -/
theorem derror (hx : GlobalModes a b x v) (hy : GlobalModes a b y w) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (error x v y w) (∑' n, force x v y w t n) t := by
  exact hasDerivAt_tsum_of_isPreconnected (g := fun n s => term x v y w s n)
    (g' := fun n s => force x v y w s n)
    (H.summable.mul_left ((cap M + 1) * (4 + 4 * cap M) + cap M ^ 2))
    isOpen_Ioo isPreconnected_Ioo (fun n _ hs => dterm hx hy H hs n)
    (fun n _ hs => force_majorant H G (Ioo_subset_Icc_self hs) n) ht
    (term_summable H G (Ioo_subset_Icc_self ht)) ht

theorem continuous_error (hx : GlobalModes a b x v) (hy : GlobalModes a b y w) :
    ContinuousOn (error x v y w) (Icc 0 T) := by
  refine continuousOn_tsum (f := fun n t => term x v y w t n) ?_
    (H.summable.mul_left (4 + 4 * cap M)) (fun n _ ht => term_bound H G ht n)
  intro n
  exact ((((hx.cv n).sub (hy.cv n)).pow 2).fun_add
    ((hx.stiffness_cont H).fun_mul (((hx.cx n).sub (hy.cx n)).pow 2))).div_const _

theorem growth (ht : t ∈ Icc 0 T) :
    (∑' n, force x v y w t n) ≤ (cap M + 1 + 4 * cap M ^ 2) * error x v y w t := by
  have hf : Summable (force x v y w t) := Summable.of_norm_bounded
    (H.summable.mul_left ((cap M + 1) * (4 + 4 * cap M) + cap M ^ 2))
    (force_majorant H G ht)
  have he := (term_summable H G ht).mul_left (cap M + 1)
  have hm := H.summable.mul_left (gap x y t ^ 2)
  have hb := hf.tsum_le_tsum (fun n => (le_abs_self _).trans
    ((Real.norm_eq_abs _).ge.trans (force_bound H G ht n))) (he.add hm)
  rw [he.tsum_add hm,tsum_mul_left,tsum_mul_left] at hb
  have h1 := mul_le_mul_of_nonneg_left (sum_le_cap M) (sq_nonneg (gap x y t))
  have h2 := mul_le_mul_of_nonneg_right (gap_sq H G ht) H.cap_pos.le
  unfold error at *
  linarith only [hb,h1,h2]

theorem zero (hx : GlobalModes a b x v) (hy : GlobalModes a b y w) (hT : 0 ≤ T) :
    error x v y w T = 0 := by
  let C := cap M + 1 + 4 * cap M ^ 2
  let f (s : ℝ) := Real.exp (-C * s) * error x v y w s
  have hf : ContinuousOn f (Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul (continuous_error H G hx hy)
  have hd (s : ℝ) (hs : s ∈ interior (Icc 0 T)) : ∃ d ≤ (0 : ℝ), HasDerivAt f d s := by
    rw [interior_Icc] at hs
    have h1 := ((hasDerivAt_id' s).const_mul (-C)).exp
    refine ⟨_,?_,h1.fun_mul (derror H G hx hy hs)⟩
    have h2 : (∑' n, force x v y w s n) ≤ C * error x v y w s :=
      growth H G (Ioo_subset_Icc_self hs)
    linarith only [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-C * s)).le]
  have hanti : AntitoneOn f (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf ?_ ?_
    · intro s hs
      obtain ⟨d,_,h⟩ := hd s hs
      exact h.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d,hd,h⟩ := hd s hs
      exact h.deriv.le.trans hd
  have hz : f 0 = 0 := by
    have ht0 (n : ℕ) : term x v y w 0 n = 0 := by
      simp [term,(hx.at_zero n).1,(hy.at_zero n).1,(hx.at_zero n).2,(hy.at_zero n).2]
    simp [f,error,ht0]
  have hb := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  rw [hz] at hb
  exact le_antisymm (nonpos_of_mul_nonpos_right hb (Real.exp_pos _))
    (tsum_nonneg fun _ => term_nonneg _ _ _ _ _ _)

end Bounds
end Comparison

/-- Uniqueness among global modal trajectories with the prescribed data,
assuming only one summable frequency moment at time zero. -/
theorem unique (hx : GlobalModes a b x v) (hy : GlobalModes a b y w)
    (hs : Summable (fun n => freq n * (a n ^ 2 + b n ^ 2))) (ht : 0 ≤ t) :
    x t = y t ∧ v t = w t := by
  rcases ht.eq_or_lt with he|ht
  · subst t
    exact ⟨funext fun n => (hx.at_zero n).1.trans (hy.at_zero n).1.symm,
           funext fun n => (hx.at_zero n).2.trans (hy.at_zero n).2.symm⟩
  obtain ⟨M,H,G⟩ := hx.envelope_pair hy hs ht
  have hz := Comparison.zero H G hx hy ht.le
  have hn (n : ℕ) : Comparison.term x v y w t n ≤ 0 := by
    rw [← hz]
    exact (Comparison.term_summable H G (right_mem_Icc.mpr ht.le)).le_tsum n
      (fun _ _ => Comparison.term_nonneg _ _ _ _ _ _)
  constructor <;> funext n
  · have h1 := (Comparison.term_controls x v y w t n).1.trans (hn n)
    have h2 := (div_le_iff₀ (freq_pos n)).mp h1
    nlinarith only [h2]
  · have h1 := (Comparison.term_controls x v y w t n).2.trans (hn n)
    have h2 := (div_le_iff₀ (freq_pos n)).mp h1
    nlinarith only [h2]

end Kirchhoff.Weights.GlobalModes

