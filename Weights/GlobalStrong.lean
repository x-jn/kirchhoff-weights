module

public import Weights.GlobalDefs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hilbert regularity for the global Kirchhoff modes

The locally summable majorant controls the actual norm of each sequence
curve. To lift a coordinate derivative, integrate the candidate derivative
in the Hilbert space and test the result with every coordinate functional.
This proves strong differentiability, also from the right at time zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology lp

namespace Kirchhoff.Weights

/-- The sequence curve has the specified coordinates on the time half-line. -/
def Represents (z : ℝ → ℕ → ℝ) (g : ℝ → lp (fun _ : ℕ => ℝ) 2) : Prop :=
  ∀ t ≥ 0, ∀ n, g t n = z t n

theorem norm_sq_real_lp (u : ℓ²(ℕ, ℝ)) :
    ‖u‖ ^ 2 = ∑' n, u n ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num) u

/-- A common summable bound on squared coordinates on every compact
time interval upgrades coordinatewise continuity to norm continuity. -/
theorem exists_continuous_representation {z : ℝ → ℕ → ℝ}
    (hc : ∀ n, ContinuousOn (fun t => z t n) (Ici 0))
    (hb : ∀ T : ℝ, 0 < T → ∃ m : ℕ → ℝ, Summable m ∧
      ∀ t ∈ Icc 0 T, ∀ n, z t n ^ 2 ≤ m n) :
    ∃ G : ℝ → ℓ²(ℕ, ℝ), Represents z G ∧ ContinuousOn G (Ici 0) := by
  have hmem (t : ℝ) (ht : 0 ≤ t) : Memℓp (z t) 2 := by
    obtain ⟨m, hm, hm'⟩ := hb (t + 1) (by linarith)
    have hs := hm.of_nonneg_of_le (g := fun n => z t n ^ 2) (fun _ => sq_nonneg _)
      (hm' t ⟨ht, by linarith⟩)
    apply memℓp_gen
    simpa using hs
  let G : ℝ → ℓ²(ℕ, ℝ) := fun t => if ht : 0 ≤ t then ⟨z t, hmem t ht⟩ else 0
  have hG : Represents z G := by
    intro t ht n
    simp only [G, dite_eq_left ht, lp.coe_mk]
  have hGc (n : ℕ) : ContinuousOn (fun t => G t n) (Ici 0) :=
    (hc n).congr fun t ht => hG t ht n
  refine ⟨G, hG, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := ht
  have ht1 : t < t + 1 := by linarith
  obtain ⟨m, hm, hm'⟩ := hb (t + 1) (by linarith)
  have hb' : ∀ᶠ s in 𝓝[Ici 0] t, ∀ n, ‖(G s n - G t n) ^ 2‖ ≤ 4 * m n := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht1)] with s hs hs'
    intro n
    rw [Real.norm_of_nonneg (sq_nonneg _), hG s hs n, hG t ht n]
    nlinarith only [hm' s ⟨hs, hs'⟩ n, hm' t ⟨ht, ht1.le⟩ n, sq_nonneg (z s n + z t n)]
  have hpoint (n : ℕ) :
      Tendsto (fun s => (G s n - G t n) ^ 2) (𝓝[Ici 0] t) (𝓝 0) := by
    have hlim : Tendsto (fun s => G s n) (𝓝[Ici 0] t) (𝓝 (G t n)) := hGc n t ht
    simpa using (hlim.sub_const (G t n)).pow 2
  have hsq : Tendsto (fun s => ‖G s - G t‖ ^ 2) (𝓝[Ici 0] t) (𝓝 0) := by
    simp only [norm_sq_real_lp]
    change Tendsto (fun s => ∑' n, (G s n - G t n) ^ 2) (𝓝[Ici 0] t) (𝓝 0)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := fun s n => (G s n - G t n) ^ 2) (g := fun _ => (0 : ℝ))
      (hm.mul_left 4) hpoint hb'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- A norm-continuous sequence of coordinate derivatives is the strong
derivative. The proof uses the Banach-valued fundamental theorem of calculus. -/
theorem Represents.hasDerivWithinAt {z : ℝ → ℕ → ℝ} {G F : ℝ → ℓ²(ℕ, ℝ)}
    (hG : Represents z G) (hc : ContinuousOn F (Ici 0))
    (hd : ∀ t ≥ 0, ∀ n, HasDerivWithinAt (fun s => z s n) (F t n) (Ici 0) t) :
    ∀ t ≥ 0, HasDerivWithinAt G (F t) (Ici 0) t := by
  have hint (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable F volume 0 t :=
    (hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have heq : ∀ t ∈ Ici (0 : ℝ), G t = G 0 + ∫ s in (0 : ℝ)..t, F s := by
    intro t ht
    apply lp.ext
    funext n
    let L : ℓ²(ℕ, ℝ) →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n
    have hc' : ContinuousOn (fun s => z s n) (Ici 0) :=
      fun s hs => (hd s hs n).continuousWithinAt
    have hL : ContinuousOn (fun s => L (F s)) (Ici 0) :=
      L.continuous.comp_continuousOn hc
    have hcoord : (∫ s in (0 : ℝ)..t, L (F s)) = z t n - z 0 n := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => z s n) ht
        (hc'.mono Icc_subset_Ici_self) ?_
        ((hL.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
      intro s hs
      exact (hd s hs.1.le n).hasDerivAt (Ici_mem_nhds hs.1)
    change G t n = G 0 n + L (∫ s in (0 : ℝ)..t, F s)
    rw [hG t ht n, hG 0 le_rfl n, ← L.intervalIntegral_comp_comm (hint t ht), hcoord]
    ring
  intro t ht
  have hlt : t < t + 1 := by linarith
  have hmem : t ∈ Icc 0 (t + 1) := ⟨ht, hlt.le⟩
  have := Fact.mk hmem
  have hcc : ContinuousOn F (Icc 0 (t + 1)) := hc.mono Icc_subset_Ici_self
  have hfull : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, F s)
      (F t) (Icc 0 (t + 1)) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (hint t ht)
      (hcc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hcc t hmem)
  have hnear : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt))
  exact ((hfull.mono_of_mem_nhdsWithin hnear).const_add (G 0)).congr heq (heq t ht)

namespace GlobalModes

variable {a b : ℕ → ℝ} {x v : ℝ → ℕ → ℝ}

/-- This lifting step also works for the original exponential weight. -/
theorem continuous_representation (h : GlobalModes a b x v)
    {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => w n * (a n ^ 2 + b n ^ 2)))
    (z : ℝ → ℕ → ℝ) (hc : ∀ n, ContinuousOn (fun t => z t n) (Ici 0))
    (hz : ∀ t ≥ 0, ∀ n, z t n ^ 2 ≤ w n * (x t n ^ 2 + v t n ^ 2)) :
    ∃ G : ℝ → ℓ²(ℕ, ℝ), Represents z G ∧ ContinuousOn G (Ici 0) := by
  apply exists_continuous_representation hc
  intro T hT
  obtain ⟨L, _, hL⟩ := h.bound T hT
  refine ⟨_, hs.mul_left L, ?_⟩
  intro t ht n
  exact (hz t ht.1 n).trans <| (mul_le_mul_of_nonneg_left (hL t ht n) (hw n)).trans_eq
    (mul_left_comm _ _ _)

/-- Compact-time regularity at the two Sobolev indices 3/4 and 1/4.
The last two derivatives are in the spectral spaces corresponding to
D(A^(1/4)) and its dual, respectively. -/
theorem strong (h : GlobalModes a b x v)
    (hs : Summable (fun n => freq n * (a n ^ 2 + b n ^ 2))) :
    ∃ X V Q P : ℝ → ℓ²(ℕ, ℝ),
      Represents (fun t n => Real.sqrt (freq n) * x t n) X ∧
      Represents (fun t n => Real.sqrt (freq n) * v t n) V ∧
      Represents (fun t n => x t n / Real.sqrt (freq n)) Q ∧
      Represents (fun t n => v t n / Real.sqrt (freq n)) P ∧
      ContinuousOn X (Ici 0) ∧ ContinuousOn V (Ici 0) ∧
      ContinuousOn Q (Ici 0) ∧ ContinuousOn P (Ici 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt Q (V t) (Ici 0) t) ∧
      (∀ t ≥ 0, HasDerivWithinAt P ((-(1 + ∑' n, x t n ^ 2)) • X t) (Ici 0) t) := by
  have hx (n : ℕ) : ContinuousOn (fun t => x t n) (Ici 0) :=
    fun t ht => (h.dx t ht n).continuousWithinAt
  have hv (n : ℕ) : ContinuousOn (fun t => v t n) (Ici 0) :=
    fun t ht => (h.dv t ht n).continuousWithinAt
  have hge (n : ℕ) : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hfx (t : ℝ) (n : ℕ) : x t n ^ 2 ≤ freq n * (x t n ^ 2 + v t n ^ 2) :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (le_mul_of_one_le_left
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hge n))
  have hfv (t : ℝ) (n : ℕ) : v t n ^ 2 ≤ freq n * (x t n ^ 2 + v t n ^ 2) :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (le_mul_of_one_le_left
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hge n))
  have lift := h.continuous_representation (w := freq) (fun n => (freq_pos n).le) hs
  obtain ⟨X, hX, hXc⟩ := lift (fun t n => Real.sqrt (freq n) * x t n)
    (fun n => continuousOn_const.mul (hx n)) (by
      intro t ht n
      rw [mul_pow, Real.sq_sqrt (freq_pos n).le]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (freq_pos n).le)
  obtain ⟨V, hV, hVc⟩ := lift (fun t n => Real.sqrt (freq n) * v t n)
    (fun n => continuousOn_const.mul (hv n)) (by
      intro t ht n
      rw [mul_pow, Real.sq_sqrt (freq_pos n).le]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (freq_pos n).le)
  obtain ⟨Q, hQ, hQc⟩ := lift (fun t n => x t n / Real.sqrt (freq n))
    (fun n => (hx n).div_const _) (by
      intro t ht n
      rw [div_pow, Real.sq_sqrt (freq_pos n).le]
      exact (div_le_self (sq_nonneg _) (hge n)).trans (hfx t n))
  obtain ⟨P, hP, hPc⟩ := lift (fun t n => v t n / Real.sqrt (freq n))
    (fun n => (hv n).div_const _) (by
      intro t ht n
      rw [div_pow, Real.sq_sqrt (freq_pos n).le]
      exact (div_le_self (sq_nonneg _) (hge n)).trans (hfv t n))
  obtain ⟨Y, hY, hYc⟩ := lift x hx (fun t _ => hfx t)
  have hc : ContinuousOn (fun t => 1 + ∑' n, x t n ^ 2) (Ici 0) := by
    refine continuousOn_const.add ((hYc.norm.pow 2).congr ?_)
    intro t ht
    change (∑' n, x t n ^ 2) = ‖Y t‖ ^ 2
    simp only [norm_sq_real_lp, hY t ht]
  have hroot (n : ℕ) : freq n / Real.sqrt (freq n) = Real.sqrt (freq n) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr (freq_pos n)).ne', ← sq, Real.sq_sqrt (freq_pos n).le]
  refine ⟨X, V, Q, P, hX, hV, hQ, hP, hXc, hVc, hQc, hPc, ?_, ?_⟩
  · apply hQ.hasDerivWithinAt hVc
    intro t ht n
    refine ((h.dx t ht n).div_const _).congr_deriv ?_
    rw [hV t ht n, mul_div_right_comm, hroot]
  · apply hP.hasDerivWithinAt (F := fun t => (-(1 + ∑' n, x t n ^ 2)) • X t)
      (hc.neg.smul hXc)
    intro t ht n
    refine ((h.dv t ht n).div_const _).congr_deriv ?_
    change _ = (-(1 + ∑' j, x t j ^ 2)) * X t n
    rw [hX t ht n, mul_div_right_comm, mul_div_right_comm, neg_div, hroot]
    ring

end GlobalModes

end Kirchhoff.Weights

