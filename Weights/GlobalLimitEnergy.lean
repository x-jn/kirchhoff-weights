module

public import Weights.GlobalDefs
public import Kirchhoff.PDE.Series
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Conservation in the first-moment class

The same first moment used in the global existence theorem permits
differentiating both series in the energy, without any higher moment.
-/

noncomputable section
namespace Kirchhoff.Weights.GlobalModes

open Set Filter
open scoped Topology

variable {a b M : ℕ → ℝ} {x v y w : ℝ → ℕ → ℝ} {t T : ℝ}

/-- A summable upper bound on the first moments, uniform on a compact time interval. -/
structure Envelope (T : ℝ) (M : ℕ → ℝ) (x v : ℝ → ℕ → ℝ) : Prop where
  summable : Summable M
  nonneg : ∀ n, 0 ≤ M n
  le : ∀ t ∈ Icc 0 T, ∀ n, freq n * (x t n ^ 2 + v t n ^ 2) ≤ M n

theorem envelope_pair (hx : GlobalModes a b x v) (hy : GlobalModes a b y w)
    (hs : Summable (fun n => freq n * (a n ^ 2 + b n ^ 2))) (hT : 0 < T) :
    ∃ M, Envelope T M x v ∧ Envelope T M y w := by
  obtain ⟨L,hL,hl⟩ := hx.bound T hT
  obtain ⟨R,hR,hr⟩ := hy.bound T hT
  let M (n : ℕ) := (L + R) * (freq n * (a n ^ 2 + b n ^ 2))
  have hm : ∀ n, 0 ≤ M n := by
    intro n
    have := freq_pos n
    unfold M
    positivity
  refine ⟨M,⟨hs.mul_left (L+R),hm,?_⟩,⟨hs.mul_left (L+R),hm,?_⟩⟩
  · intro t ht n
    unfold M
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hl t ht n).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR.le) (by positivity))) (freq_pos n).le
  · intro t ht n
    unfold M
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hr t ht n).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le) (by positivity))) (freq_pos n).le

def cap (M : ℕ → ℝ) : ℝ := 1 + ∑' j, M j

theorem sum_le_cap (M : ℕ → ℝ) : (∑' n, M n) ≤ cap M := le_add_of_nonneg_left zero_le_one

def stiffness (x : ℝ → ℕ → ℝ) (t : ℝ) : ℝ := 1 + modalStrain x t

def flux (x v : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ := freq n * (2 * x t n * v t n)

def rate (x v : ℝ → ℕ → ℝ) (t : ℝ) : ℝ := ∑' n, flux x v t n

theorem stiffness_ge (x : ℝ → ℕ → ℝ) (t : ℝ) : 1 ≤ stiffness x t :=
  le_add_of_nonneg_right (tsum_nonneg fun _ => sq_nonneg _)

theorem stiffness_pos (x : ℝ → ℕ → ℝ) (t : ℝ) : 0 < stiffness x t :=
  zero_lt_one.trans_le (stiffness_ge _ _)

namespace Envelope

variable (H : Envelope T M x v)
include H

theorem cap_pos : 0 < cap M := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg H.nonneg)

theorem raw (ht : t ∈ Icc 0 T) (n : ℕ) : x t n ^ 2 + v t n ^ 2 ≤ M n :=
  (le_mul_of_one_le_left (by positivity : 0 ≤ x t n ^ 2 + v t n ^ 2)
    (show 1 ≤ freq n from le_add_of_nonneg_left (Nat.cast_nonneg n))).trans (H.le t ht n)

theorem xsq (ht : t ∈ Icc 0 T) (n : ℕ) : x t n ^ 2 ≤ M n :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (H.raw ht n)

theorem vsq (ht : t ∈ Icc 0 T) (n : ℕ) : v t n ^ 2 ≤ M n :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (H.raw ht n)

theorem sum_xsq (ht : t ∈ Icc 0 T) : Summable (fun n => x t n ^ 2) :=
  .of_nonneg_of_le (fun _ => sq_nonneg _) (H.xsq ht) H.summable

theorem sum_vsq (ht : t ∈ Icc 0 T) : Summable (fun n => v t n ^ 2) :=
  .of_nonneg_of_le (fun _ => sq_nonneg _) (H.vsq ht) H.summable

theorem stiffness_le (ht : t ∈ Icc 0 T) : stiffness x t ≤ cap M :=
  add_le_add le_rfl ((H.sum_xsq ht).tsum_le_tsum (H.xsq ht) H.summable)

theorem flux_bound (ht : t ∈ Icc 0 T) (n : ℕ) : ‖flux x v t n‖ ≤ M n := by
  rw [flux, Real.norm_eq_abs, abs_mul, abs_of_pos (freq_pos n)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (freq_pos n).le) (H.le t ht n)
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (x t n + v t n),sq_nonneg (x t n - v t n)]

theorem flux_summable (ht : t ∈ Icc 0 T) : Summable (flux x v t) :=
  Summable.of_norm_bounded H.summable (H.flux_bound ht)

theorem rate_le (ht : t ∈ Icc 0 T) : |rate x v t| ≤ cap M := by
  rw [rate, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (H.flux_summable ht).norm).trans
    (((H.flux_summable ht).norm.tsum_le_tsum (H.flux_bound ht) H.summable).trans (sum_le_cap M))

end Envelope

theorem cx (h : GlobalModes a b x v) (n : ℕ) :
    ContinuousOn (fun t => x t n) (Icc 0 T) :=
  fun _ ht => (h.dx _ ht.1 n).continuousWithinAt.mono Icc_subset_Ici_self

theorem cv (h : GlobalModes a b x v) (n : ℕ) :
    ContinuousOn (fun t => v t n) (Icc 0 T) :=
  fun _ ht => (h.dv _ ht.1 n).continuousWithinAt.mono Icc_subset_Ici_self

theorem strain_cont (h : GlobalModes a b x v) (H : Envelope T M x v) :
    ContinuousOn (modalStrain x) (Icc 0 T) :=
  continuousOn_tsum (fun n => (h.cx n).pow 2) H.summable
    (fun n _ ht => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (H.xsq ht n))

theorem stiffness_cont (h : GlobalModes a b x v) (H : Envelope T M x v) :
    ContinuousOn (stiffness x) (Icc 0 T) :=
  continuousOn_const.fun_add (h.strain_cont H)

theorem kinetic_cont (h : GlobalModes a b x v) (H : Envelope T M x v) :
    ContinuousOn (modalStrain v) (Icc 0 T) :=
  continuousOn_tsum (fun n => (h.cv n).pow 2) H.summable
    (fun n _ ht => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (H.vsq ht n))

theorem dx' (h : GlobalModes a b x v) (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun s => x s n) (freq n * v t n) t :=
  (h.dx t ht.le n).hasDerivAt (Ici_mem_nhds ht)

theorem dv' (h : GlobalModes a b x v) (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun s => v s n) (-freq n * stiffness x t * x t n) t :=
  (h.dv t ht.le n).hasDerivAt (Ici_mem_nhds ht)

theorem strain_deriv (h : GlobalModes a b x v) (H : Envelope T M x v) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (modalStrain x) (rate x v t) t := by
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n s => x s n ^ 2)
    (g' := fun n s => flux x v s n) H.summable isOpen_Ioo isPreconnected_Ioo ?_
    (fun n s hs => H.flux_bound (Ioo_subset_Icc_self hs) n) ht
    (H.sum_xsq (Ioo_subset_Icc_self ht)) ht
  intro n s hs
  apply ((h.dx' hs.1 n).fun_pow 2).congr_deriv
  unfold flux
  push_cast
  ring

theorem stiffness_deriv (h : GlobalModes a b x v) (H : Envelope T M x v) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (stiffness x) (rate x v t) t :=
  (h.strain_deriv H ht).const_add 1

theorem kinetic_deriv (h : GlobalModes a b x v) (H : Envelope T M x v) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (modalStrain v) (-stiffness x t * rate x v t) t := by
  rw [rate, ← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n s => v s n ^ 2)
    (g' := fun n s => -stiffness x s * flux x v s n)
    (H.summable.mul_left (cap M)) isOpen_Ioo isPreconnected_Ioo ?_ ?_ ht
    (H.sum_vsq (Ioo_subset_Icc_self ht)) ht
  · intro n s hs
    apply ((h.dv' hs.1 n).fun_pow 2).congr_deriv
    unfold flux
    push_cast
    ring
  · intro n s hs
    rw [norm_mul,norm_neg,Real.norm_of_nonneg (stiffness_pos x s).le]
    exact mul_le_mul (H.stiffness_le (Ioo_subset_Icc_self hs))
      (H.flux_bound (Ioo_subset_Icc_self hs) n) (norm_nonneg _) H.cap_pos.le

/-- The physical doubled energy is constant on the entire half-line. -/
theorem conserved (h : GlobalModes a b x v)
    (hs : Summable (fun n => freq n * (a n ^ 2 + b n ^ 2))) (ht : 0 ≤ t) :
    modalEnergy 1 x v t = modalEnergy 1 x v 0 := by
  obtain ⟨M,H,_⟩ := h.envelope_pair h hs (T := t+1) (by linarith)
  have hc : ContinuousOn (modalEnergy 1 x v) (Icc 0 (t+1)) := by
    have hu := h.strain_cont H
    exact ((h.kinetic_cont H).fun_add (continuousOn_const.fun_mul hu)).fun_add
      ((hu.pow 2).div_const 2)
  have hd : ∀ s ∈ interior (Icc 0 (t+1)), HasDerivAt (modalEnergy 1 x v) 0 s := by
    rw [interior_Icc]
    intro s hst
    have hu := h.strain_deriv H hst
    apply (((h.kinetic_deriv H hst).fun_add (hu.const_mul 1)).fun_add
      ((hu.fun_pow 2).div_const 2)).congr_deriv
    unfold stiffness
    push_cast
    ring
  have hdiff : DifferentiableOn ℝ (modalEnergy 1 x v) (interior (Icc 0 (t+1))) :=
    fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  have ht' : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one _).le⟩
  have h0 : 0 ∈ Icc 0 (t+1) := ⟨le_rfl,by linarith⟩
  exact le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc hdiff
      (fun s hs => (hd s hs).deriv.le) h0 ht' ht)
    (monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc hdiff
      (fun s hs => (hd s hs).deriv.ge) h0 ht' ht)

end Kirchhoff.Weights.GlobalModes
