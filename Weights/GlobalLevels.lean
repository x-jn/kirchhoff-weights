module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Global energy control from a divergent monotone weight

A dyadic level argument for the known global direction of the Kirchhoff
threshold. It uses the original weight at every cutoff, including at jumps.
The scalar function can be the time integral of the first frequency moment
of the modal energies. The bound is independent of the Galerkin cutoff.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Kirchhoff.Weights

/-- The upper dyadic sums dominate the integral. The local integrability
proof needs only monotonicity of the weight on its actual domain. -/
theorem integrableOn_of_summable_dyadic {phi : ℝ → ℝ}
    (hnn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ phi x)
    (hmono : MonotoneOn phi (Ici 1))
    (hsum : Summable (fun n : ℕ => phi (2 ^ (n + 1)) / 2 ^ n)) :
    IntegrableOn (fun x => phi x / x ^ 2) (Ici (1 : ℝ)) := by
  let s (n : ℕ) := Icc ((2 : ℝ) ^ n) (2 ^ (n + 1))
  have hcover : Ici (1 : ℝ) ⊆ ⋃ n, s n := by
    intro x hx
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (mem_Ici.mp hx) (by norm_num : (1 : ℝ) < 2)
    exact mem_iUnion.mpr ⟨n, hn, hn'.le⟩
  have hdy (n : ℕ) : (2 : ℝ) ^ n ∈ Ici 1 :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hsub (n : ℕ) : s n ⊆ Ici (1 : ℝ) :=
    fun _ hx => (mem_Ici.mp (hdy n)).trans hx.1
  refine IntegrableOn.mono_set ?_ hcover
  refine integrableOn_iUnion_of_summable_integral_norm ?_ ?_
  · intro n
    have hi : IntegrableOn phi (s n) :=
      (hmono.mono (hsub n)).integrableOn_isCompact isCompact_Icc
    have hc : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (s n) := by
      refine (continuousOn_id.pow 2).inv₀ ?_
      intro x hx
      have hx' : 0 < x := zero_lt_one.trans_le (hsub n hx)
      exact pow_ne_zero 2 hx'.ne'
    simp only [div_eq_mul_inv]
    exact hi.mul_continuousOn hc isCompact_Icc
  · refine hsum.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro n
    have hbound : ∀ x ∈ s n, ‖‖phi x / x ^ 2‖‖ ≤ phi (2 ^ (n + 1)) / (2 ^ n) ^ 2 := by
      intro x hx
      have hpx := hnn x (hsub n hx)
      rw [norm_norm, Real.norm_of_nonneg (div_nonneg hpx (sq_nonneg _))]
      exact div_le_div₀ (hnn _ (hdy (n + 1)))
        (hmono (hsub n hx) (hdy (n + 1)) hx.2) (by positivity)
        (pow_le_pow_left₀ (by positivity) hx.1 2)
    have hv : volume.real (s n) = (2 : ℝ) ^ n := by
      have hp : 0 < (2 : ℝ) ^ n := by positivity
      dsimp [s]
      rw [pow_succ, Real.volume_real_Icc_of_le (by linarith)]
      ring
    calc
      _ ≤ ‖∫ x in s n, ‖phi x / x ^ 2‖‖ := le_abs_self _
      _ ≤ _ := norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hbound
      _ = _ := by
        rw [hv, sq, div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity)]

/-- Sum of the increments divided by the upper frequencies of their blocks. -/
def dyadicLevelCost (b : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (b (j + 1) - b j) / 2 ^ (j + 1)

/-- Finite summation by parts, keeping both endpoint terms. -/
theorem dyadicLevelCost_identity (b : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, b (j + 1) / 2 ^ j) + 2 * (b N / 2 ^ N) =
      4 * dyadicLevelCost b N + 2 * b 0 := by
  unfold dyadicLevelCost
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    rw [div_mul_eq_div_div, div_mul_eq_div_div, sub_div]
    linarith only [ih]

/-- Non-integrability forces an unbounded time cost. No bound on adjacent
ratios and no continuity or strict increase of the weight is used. -/
theorem exists_dyadicLevelCost_gt {phi : ℝ → ℝ}
    (hnn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ phi x)
    (hmono : MonotoneOn phi (Ici 1))
    (hdiv : ¬ IntegrableOn (fun x => phi x / x ^ 2) (Ici (1 : ℝ)))
    {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∃ N, M < dyadicLevelCost (fun n => r * phi (2 ^ n)) N := by
  by_contra! h
  have hp (n : ℕ) : 0 ≤ phi (2 ^ n) :=
    hnn _ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  apply hdiv
  apply integrableOn_of_summable_dyadic hnn hmono
  refine summable_of_sum_range_le (c := (4 * M + 2 * (r * phi 1)) / r)
    (fun n => div_nonneg (hp _) (by positivity)) ?_
  intro n
  have hi := dyadicLevelCost_identity (fun j => r * phi (2 ^ j)) n
  simp only [pow_zero] at hi
  have hn := div_nonneg (mul_nonneg hr.le (hp n)) (show 0 ≤ (2 : ℝ) ^ n by positivity)
  rw [le_div_iff₀ hr, mul_comm, Finset.mul_sum]
  simp only [← mul_div_assoc]
  linarith only [hi, hn, h n]

private theorem increment_le_of_hasDerivAt {D : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn D (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ w, HasDerivAt D w t ∧ w ≤ M) :
    D b - D a ≤ M * (b - a) := by
  rcases hab.eq_or_lt with he | hlt
  · simp [he]
  have hdiff : DifferentiableOn ℝ D (Ioo a b) := by
    intro t ht
    obtain ⟨w, hw, _⟩ := hd t ht
    exact hw.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, hs⟩ := exists_deriv_eq_slope D hlt hc hdiff
  obtain ⟨w, hw, hM⟩ := hd t ht
  rw [hw.deriv] at hs
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (hs ▸ hM)

/-- Crossing the first N levels takes at least their accumulated cost
divided by C. Equal consecutive levels require no positive crossing time. -/
theorem dyadicLevelCost_le {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hbm : Monotone b)
    {C T : ℝ} (hC : 0 ≤ C) {D : ℝ → ℝ} (h0 : D 0 = 0)
    (hc : ContinuousOn D (Icc 0 T)) (hm : MonotoneOn D (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ w, HasDerivAt D w t ∧
      ∀ n : ℕ, D t ≤ b n → w ≤ C * 2 ^ n)
    (N : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (hD : b N ≤ D t) :
    dyadicLevelCost b N ≤ C * t := by
  have hit (n : ℕ) {u : ℝ} (hu : u ∈ Icc 0 T) (h : b n ≤ D u) :
      ∃ s ∈ Icc 0 u, D s = b n :=
    intermediate_value_Icc hu.1 (hc.mono (Icc_subset_Icc le_rfl hu.2))
      (show b n ∈ Icc (D 0) (D u) from ⟨by rw [h0]; exact hb n, h⟩)
  induction N generalizing t with
  | zero =>
    simpa [dyadicLevelCost] using mul_nonneg hC ht.1
  | succ n ih =>
    obtain ⟨s, hs, hDs⟩ := hit (n + 1) ht hD
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    obtain ⟨u, hu, hDu⟩ := hit n hsT ((hbm n.le_succ).trans hDs.ge)
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hsT.2⟩
    have hinc : D s - D u ≤ C * 2 ^ (n + 1) * (s - u) := by
      refine increment_le_of_hasDerivAt hu.2 (hc.mono (Icc_subset_Icc hu.1 hsT.2)) ?_
      intro v hv
      have hvT : v ∈ Ioo 0 T := ⟨hu.1.trans_lt hv.1, hv.2.trans_le hsT.2⟩
      obtain ⟨w, hw, hwle⟩ := hd v hvT
      have hvb := (hm (Ioo_subset_Icc_self hvT) hsT hv.2.le).trans hDs.le
      exact ⟨w, hw, hwle (n + 1) hvb⟩
    rw [hDs, hDu] at hinc
    have hstep : (b (n + 1) - b n) / 2 ^ (n + 1) ≤ C * (s - u) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n + 1))]
      exact hinc.trans_eq (by ring)
    calc
      dyadicLevelCost b (n + 1) =
          dyadicLevelCost b n + (b (n + 1) - b n) / 2 ^ (n + 1) :=
        Finset.sum_range_succ _ _
      _ ≤ C * u + C * (s - u) := add_le_add (ih huT hDu.ge) hstep
      _ = C * s := by ring
      _ ≤ C * t := mul_le_mul_of_nonneg_left hs.2 hC

/-- Uniform a priori bound on a compact interval. The constant is chosen
before the function D, so the same bound works for every truncation. -/
theorem globalLevels_bound {phi : ℝ → ℝ}
    (hnn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ phi x)
    (hmono : MonotoneOn phi (Ici 1))
    (hdiv : ¬ IntegrableOn (fun x => phi x / x ^ 2) (Ici (1 : ℝ)))
    {r C T : ℝ} (hr : 0 < r) (hC : 0 < C) (hT : 0 < T) :
    ∃ L : ℝ, ∀ D : ℝ → ℝ, D 0 = 0 →
      ContinuousOn D (Icc 0 T) → MonotoneOn D (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, ∃ w, HasDerivAt D w t ∧
        ∀ a : ℝ, 1 ≤ a → D t ≤ r * phi a → w ≤ C * a) →
      ∀ t ∈ Icc 0 T, D t ≤ L := by
  let b (n : ℕ) : ℝ := r * phi (2 ^ n)
  have hdy (n : ℕ) : (2 : ℝ) ^ n ∈ Ici 1 :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hb (n : ℕ) : 0 ≤ b n := mul_nonneg hr.le (hnn _ (hdy n))
  have hbm : Monotone b := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (hmono (hdy i) (hdy j)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij)) hr.le
  obtain ⟨N, hN⟩ := exists_dyadicLevelCost_gt hnn hmono hdiv hr (C * T)
  refine ⟨b N, ?_⟩
  intro D h0 hc hm hd t ht
  have hmem : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  refine (hm ht hmem ht.2).trans (le_of_not_ge ?_)
  intro hDT
  apply hN.not_ge
  refine dyadicLevelCost_le hb hbm hC.le h0 hc hm ?_ N hmem hDT
  intro u hu
  obtain ⟨w, hw, hwle⟩ := hd u hu
  exact ⟨w, hw, fun j => hwle (2 ^ j) (hdy j)⟩

end Kirchhoff.Weights

