module

public import Weights.GlobalDefs
public import Kirchhoff.Analysis.Diagonal
public import Kirchhoff.Analysis.Limit

@[expose] public section

/-!
# Global compactness with controlled modal energies

The conserved finite-dimensional energy supplies compactness in each mode
on the whole time axis. To identify the equation on positive times we use
a common local bound for the *squares* of the modes. This suffices even for
data whose Fourier coefficients have no higher summable moments.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter Analysis.Limit
open scoped Topology NNReal

namespace Galerkin

variable {a b : ℕ → ℝ}

/-- The finite system rewritten in the infinite sequence space. -/
theorem coeff_eq (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    Modal.coeff 1 (trunc a b N t) = 1 + ∑' n, tx a b N t n ^ 2 := by
  have hz : ∀ n ∉ Finset.range N, tx a b N t n ^ 2 = 0 := by
    intro n hn
    simp [tx, show ¬ n < N by simpa using hn]
  unfold Modal.coeff
  rw [tsum_eq_sum hz, ← Fin.sum_univ_eq_sum_range]
  simp [tx]

theorem derivatives (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => tx a b N s n) (freq n * tv a b N t n) t ∧
    HasDerivAt (fun s => tv a b N s n)
      (-freq n * Modal.coeff 1 (trunc a b N t) * tx a b N t n) t := by
  by_cases hn : n < N
  · have h := Modal.hasDerivAt_field_iff.mp
      (Modal.hasDerivAt_flow 1 (fun i : Fin N => freq i) (fun i => a i, fun i => b i) t)
    simpa only [tx,tv,hn,dite_eq_left,trunc] using And.intro (h.1 ⟨n,hn⟩) (h.2 ⟨n,hn⟩)
  · simp only [tx,tv,dite_eq_right hn,mul_zero]
    exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩

/-- Uniform bounds hold even on negative times. No estimate for the
weighted energy is required for this compactness step. -/
theorem bounded (hs : Summable (fun n => a n ^ 2 + b n ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N t n,
      |tx a b N t n| ≤ C ∧ |tv a b N t n| ≤ C ∧ |Modal.coeff 1 (trunc a b N t)| ≤ C := by
  let s := ∑' n, (a n ^ 2 + b n ^ 2)
  have hs₀ : 0 ≤ s := tsum_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  let C := s + s ^ 2 / 2 + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro N t n
  have he : Modal.energy 1 (trunc a b N t) ≤ s + s ^ 2 / 2 := by
    have hsum : (∑ i : Fin N, a i ^ 2) + (∑ i : Fin N, b i ^ 2) ≤ s := by
      rw [← Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range
        (fun n => a n ^ 2 + b n ^ 2) N]
      exact hs.sum_le_tsum _ fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hx : 0 ≤ ∑ i : Fin N, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv : 0 ≤ ∑ i : Fin N, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ hx (le_trans (le_add_of_nonneg_right hv) hsum) 2
    rw [trunc, Modal.energy_flow, Modal.energy]
    dsimp only
    linarith
  let z := trunc a b N t
  have hx : 0 ≤ ∑ i, z.1 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i, z.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∑ i, z.2 i ^ 2) + 1 * (∑ i, z.1 i ^ 2) + (∑ i, z.1 i ^ 2)^2 / 2 ≤ s + s^2/2 at he
  have hsx : (∑ i, z.1 i ^ 2) + 1 ≤ C := by
    unfold C; linarith [sq_nonneg (∑ i, z.1 i ^ 2)]
  have hsv : (∑ i, z.2 i ^ 2) + 1 ≤ C := by
    unfold C; linarith [sq_nonneg (∑ i, z.1 i ^ 2)]
  have hp : |Modal.coeff 1 z| ≤ C := by
    unfold Modal.coeff
    rw [abs_of_nonneg (add_nonneg zero_le_one hx), add_comm]
    exact hsx
  by_cases hn : n < N
  · have bound (f : Fin N → ℝ) (hf : (∑ i, f i ^ 2) + 1 ≤ C) : |f ⟨n,hn⟩| ≤ C := by
      have hj : f ⟨n,hn⟩ ^ 2 ≤ ∑ i, f i ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (f ⟨n,hn⟩ + 1), sq_nonneg (f ⟨n,hn⟩ - 1)]
    simp only [tx,tv,dite_eq_left hn]
    exact ⟨bound z.1 hsx, bound z.2 hsv, hp⟩
  · simp only [tx,tv,dite_eq_right hn,abs_zero]
    exact ⟨hc.le,hc.le,hp⟩

/-- Extract both coordinates and all modes in a single diagonal step. -/
theorem extract (hs : Summable (fun n => a n ^ 2 + b n ^ 2)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ x v : ℝ → ℕ → ℝ,
      ∀ T : ℝ, Converges T (fun N => tx a b (p N)) x ∧
        Converges T (fun N => tv a b (p N)) v := by
  obtain ⟨C,hC,hb⟩ := bounded hs
  let Y (N : ℕ) (t : ℝ) (i : ℕ ⊕ ℕ) : ℝ := Sum.elim (tx a b N t) (tv a b N t) i
  let L : ℕ ⊕ ℕ → ℝ≥0 := Sum.elim
    (fun n => ⟨freq n * C, (mul_pos (freq_pos n) hC).le⟩)
    (fun n => ⟨freq n * C * C, (mul_pos (mul_pos (freq_pos n) hC) hC).le⟩)
  have lip : ∀ i N, LipschitzWith (L i) (fun t => Y N t i) := by
    rintro (n | n) N
    · refine lipschitzWith_of_nnNorm_deriv_le
        (fun t => (derivatives a b N t n).1.differentiableAt) ?_
      intro t
      change ‖deriv (fun t => tx a b N t n) t‖ ≤ freq n * C
      rw [(derivatives a b N t n).1.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (freq_pos n)]
      exact mul_le_mul_of_nonneg_left (hb N t n).2.1 (freq_pos n).le
    · refine lipschitzWith_of_nnNorm_deriv_le
        (fun t => (derivatives a b N t n).2.differentiableAt) ?_
      intro t
      change ‖deriv (fun t => tv a b N t n) t‖ ≤ freq n * C * C
      rw [(derivatives a b N t n).2.deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (freq_pos n)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb N t n).2.2 (freq_pos n).le)
        (hb N t n).1 (abs_nonneg _) (mul_pos (freq_pos n) hC).le
  have hb' : ∀ N t i, |Y N t i| ≤ C := by
    rintro N t (n | n)
    · exact (hb N t n).1
    · exact (hb N t n).2.1
  obtain ⟨p,hp,y,_,_,hy⟩ := diagonal_compact_lipschitz (a := Y) (B := fun _ => C) lip hb'
  exact ⟨p,hp,fun t n => y t (.inl n),fun t n => y t (.inr n),
    fun _ => ⟨fun _ _ n => hy _ isCompact_Icc (.inl n),
              fun _ _ n => hy _ isCompact_Icc (.inr n)⟩⟩

variable {p : ℕ → ℕ} {x v : ℝ → ℕ → ℝ}

/-- Uniform convergence of the second right-hand side follows from
dominated convergence for the series in the space of continuous paths. -/
theorem acceleration (hs : Summable (fun n => a n ^ 2 + b n ^ 2)) (h : Controlled a b)
    {T : ℝ} (hx : Converges T (fun N => tx a b (p N)) x) :
    Converges T
      (fun N t n => -freq n * Modal.coeff 1 (trunc a b (p N) t) * tx a b (p N) t n)
      (fun t n => -freq n * (1 + ∑' j, x t j ^ 2) * x t n) := by
  intro τ hτ n
  obtain ⟨L,hL,hb⟩ := h (τ+1) (by linarith [hτ.1])
  have hc (N j : ℕ) : Continuous (fun t => tx a b (p N) t j) :=
    continuous_iff_continuousAt.mpr fun t => (derivatives a b (p N) t j).1.continuousAt
  have hc' (j : ℕ) : ContinuousOn (fun t => x t j) (Icc 0 τ) :=
    (hx τ hτ j).continuousOn (Eventually.of_forall fun N => (hc N j).continuousOn).frequently
  let P (N j : ℕ) : C(Icc (0 : ℝ) τ, ℝ) :=
    ⟨_, ((hc N j).continuousOn (s := Icc 0 τ)).domRestrict⟩
  let q (j : ℕ) : C(Icc (0 : ℝ) τ, ℝ) := ⟨_, (hc' j).domRestrict⟩
  have hp (j : ℕ) : Tendsto (fun N => P N j) atTop (𝓝 (q j)) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hx τ hτ j))
  have hP (N j : ℕ) : ‖P N j ^ 2‖ ≤ L * (a j ^ 2 + b j ^ 2) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
    intro t
    change ‖tx a b (p N) t j ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
      (hb _ t ⟨t.2.1,t.2.2.trans (le_add_of_nonneg_right zero_le_one)⟩ j)
  have hsP (N : ℕ) : Summable (fun j => P N j ^ 2) :=
    .of_norm_bounded (hs.mul_left L) (hP N)
  have hsq : Summable (fun j => q j ^ 2) :=
    .of_norm_bounded (hs.mul_left L) fun j => le_of_tendsto ((hp j).pow 2).norm
      (Eventually.of_forall fun N => hP N j)
  have hu := tendsto_tsum_of_dominated_convergence
    (f := fun N j => P N j ^ 2) (g := fun j => q j ^ 2) (hs.mul_left L)
    (fun j => (hp j).pow 2) (Eventually.of_forall hP)
  let c : C(Icc (0 : ℝ) τ, ℝ) := ContinuousMap.const _ (-freq n)
  have H := ContinuousMap.tendsto_iff_tendstoUniformly.mp (((hu.const_add 1).const_mul c).mul (hp n))
  have heq : ⇑(c * (1 + ∑' j, q j ^ 2) * q n) =
      fun t : Icc (0:ℝ) τ => -freq n * (1 + ∑' j, x t j ^ 2) * x t n := by
    funext t
    simp only [mul_apply, add_apply, one_apply, tsum_apply hsq, pow_apply]
    rfl
  rw [heq] at H
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  simpa only [mul_apply, add_apply, one_apply, tsum_apply (hsP _), pow_apply, coeff_eq,
    Function.comp_def, c, ContinuousMap.const_apply, P, ContinuousMap.coe_mk,
    Set.domRestrict_apply] using H

end Galerkin

/-- One real infinite family solving the Kirchhoff system for every
nonnegative time, with the same local energy majorants as the finite systems. -/
theorem globalModes {a b : ℕ → ℝ}
    (hs : Summable (fun n => a n ^ 2 + b n ^ 2)) (h : Controlled a b) :
    ∃ x v, GlobalModes a b x v := by
  obtain ⟨p,hp,x,v,hl⟩ := Galerkin.extract hs
  have coord (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      Tendsto (fun N => tx a b (p N) t n) atTop (𝓝 (x t n)) ∧
      Tendsto (fun N => tv a b (p N) t n) atTop (𝓝 (v t n)) := by
    have ht' : t ∈ Ico (0:ℝ) (t+1) := ⟨ht,lt_add_one _⟩
    exact ⟨(hl (t+1)).1.coord ht' n, (hl (t+1)).2.coord ht' n⟩
  have hb (T : ℝ) (hT : 0 < T) : ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc 0 T, ∀ n,
      x t n ^ 2 + v t n ^ 2 ≤ L * (a n ^ 2 + b n ^ 2) := by
    obtain ⟨L,hL,hm⟩ := h T hT
    refine ⟨L,hL,?_⟩
    intro t ht n
    obtain ⟨hx,hv⟩ := coord t ht.1 n
    exact le_of_tendsto ((hx.pow 2).add (hv.pow 2)) (Eventually.of_forall fun N => hm (p N) t ht n)
  refine ⟨x,v,?_,hb,?_,?_,?_⟩
  · intro n
    obtain ⟨hx,hv⟩ := coord 0 le_rfl n
    have he : ∀ᶠ N in atTop, n < p N := hp.tendsto_atTop.eventually (eventually_gt_atTop n)
    constructor
    · exact tendsto_nhds_unique_of_eventuallyEq hx tendsto_const_nhds
        (he.mono fun N hN => by simp [tx,hN,trunc])
    · exact tendsto_nhds_unique_of_eventuallyEq hv tendsto_const_nhds
        (he.mono fun N hN => by simp [tv,hN,trunc])
  · intro t ht
    obtain ⟨L,_,hL⟩ := hb (t+1) (by linarith)
    exact Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n =>
      le_trans (le_add_of_nonneg_right (sq_nonneg _))
        (hL t ⟨ht,(lt_add_one _).le⟩ n)) (hs.mul_left L)
  · intro t ht n
    obtain ⟨hx,hv⟩ := hl (t+1)
    exact deriv_x (fun N t n => (Galerkin.derivatives a b (p N) t n).1) hx hv
      (fun N n => continuous_iff_continuousAt.mpr fun s =>
        (Galerkin.derivatives a b (p N) s n).2.continuousAt) t ⟨ht,lt_add_one _⟩ n
  · intro t ht n
    obtain ⟨hx,hv⟩ := hl (t+1)
    have hu := Galerkin.acceleration hs h hx
    refine equations (fun N t n => (Galerkin.derivatives a b (p N) t n).2) hv hu ?_
      t ⟨ht,lt_add_one _⟩ n
    intro τ _ j
    refine Eventually.of_forall fun N => Continuous.continuousOn ?_
    have hc : Continuous (fun s => Modal.coeff 1 (trunc a b (p N) s)) :=
      (Modal.contDiff_coeff 1 1).continuous.comp (Modal.contDiff_flow _ _ _).continuous
    have hcx : Continuous (fun s => tx a b (p N) s j) :=
      continuous_iff_continuousAt.mpr fun s => (Galerkin.derivatives a b (p N) s j).1.continuousAt
    exact (continuous_const.mul hc).mul hcx

end Kirchhoff.Weights

