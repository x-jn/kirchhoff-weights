module

public import Weights.DCDefs
public import Weights.DCAssociatedIntegral
public import Weights.TailIntegral
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# One integrable weight for all Denjoy–Carleman dilations

Keep only a sufficiently small tail of each dilate. The cutoffs tend to
infinity, so the envelope is pointwise a finite maximum. Its full integral
is bounded by the sum of the tail budgets, by nonnegative Tonelli.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- Choose increasing cutoffs, with a summable budget for the n-th tail. -/
private theorem dc_cutoffs {f : ℕ → ℝ → ℝ}
    (hi : ∀ n, IntegrableOn (fun x => f n x / x ^ 2) (Ici 1)) :
    ∃ L : ℕ → ℝ, StrictMono L ∧ Tendsto L atTop atTop ∧
      ∀ n, 1 ≤ L n ∧ tail (f n) (L n) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have he (n : ℕ) : ∃ b : ℝ, ∀ a ≥ b, 1 ≤ a ∧ tail (f n) a ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    apply eventually_atTop.mp
    have hp := pow_pos (half_pos (zero_lt_one : (0 : ℝ) < 1)) (n + 1)
    exact (eventually_ge_atTop _).and ((tendsto_tail (hi n)).eventually (ge_mem_nhds hp))
  choose b hb using he
  have hb1 (n : ℕ) : 1 ≤ b n := (hb n _ le_rfl).1
  have hb0 (n : ℕ) : 0 < b n := zero_lt_one.trans_le (hb1 n)
  let L (n : ℕ) := ∑ i ∈ Finset.range (n + 1), b i
  refine ⟨L, strictMono_nat_of_lt_succ (fun n => ?_), ?_, fun n => hb n (L n) ?_⟩
  · rw [show L (n+1) = L n + b (n+1) from Finset.sum_range_succ _ _]
    exact lt_add_of_pos_right _ (hb0 _)
  · apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    have h := Finset.sum_le_sum (s := Finset.range (n + 1)) (fun i _ => hb1 i)
    exact le_trans (Nat.cast_le.mpr (Nat.le_succ n)) (by simpa [L] using h : ((n+1 : ℕ) : ℝ) ≤ L n)
  · rw [show L n = (∑ i ∈ Finset.range n, b i) + b n from Finset.sum_range_succ _ _]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => (hb0 i).le))

/-- All dilations use this same envelope. The additive error below the cutoff
is the single value of the dilated weight at that cutoff. -/
theorem weight_diagonal {f : ℕ → ℝ → ℝ}
    (hn : ∀ n, ∀ x ∈ Ici (1 : ℝ), 0 ≤ f n x)
    (hm : ∀ n, MonotoneOn (f n) (Ici 1))
    (hi : ∀ n, IntegrableOn (fun x => f n x / x ^ 2) (Ici 1)) :
    ∃ (φ : ℝ → ℝ) (L : ℕ → ℝ), (∀ x, 0 ≤ φ x) ∧ Monotone φ ∧
      IntegrableOn (fun x => φ x / x ^ 2) (Ici 1) ∧
      StrictMono L ∧ Tendsto L atTop atTop ∧ (∀ n, 1 ≤ L n) ∧
      (∀ n x, L n ≤ x → f n x ≤ φ x) ∧
      (∀ n x, 1 ≤ x → f n x ≤ φ x + f n (L n)) := by
  obtain ⟨L,hLmono,hLtop,hL⟩ := dc_cutoffs hi
  let g (n : ℕ) : ℝ → ℝ := (Ici (L n)).indicator (f n)
  have hg0 (n : ℕ) (x : ℝ) : 0 ≤ g n x := by
    by_cases hx : x ∈ Ici (L n)
    · rw [show g n x = f n x from indicator_of_mem hx _]
      exact hn n x ((hL n).1.trans hx)
    · rw [show g n x = 0 from indicator_of_notMem hx _]
  have hgm (n : ℕ) : Monotone (g n) := by
    intro x y hxy
    by_cases hx : x ∈ Ici (L n)
    · have hy : y ∈ Ici (L n) := le_trans hx hxy
      simp only [g, indicator_of_mem hx, indicator_of_mem hy]
      exact hm n ((hL n).1.trans hx) ((hL n).1.trans hy) hxy
    · rw [show g n x = 0 from indicator_of_notMem hx _]
      exact hg0 n y
  have hsum (x : ℝ) : Summable (fun n => g n x) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hLtop.eventually (eventually_gt_atTop x))
    refine summable_of_ne_finset_zero (s := Finset.range N) (fun n hn' => ?_)
    have hx : x ∉ Ici (L n) := not_le.mpr (hN n (le_of_not_gt (mt Finset.mem_range.mpr hn')))
    exact indicator_of_notMem hx _
  let φ (x : ℝ) := ⨆ n, g n x
  have hbound (x : ℝ) (n : ℕ) : g n x ≤ ∑' i, g i x :=
    (hsum x).le_tsum n (fun i _ => hg0 i x)
  have hmajor (n : ℕ) (x : ℝ) : g n x ≤ φ x := by
    refine le_ciSup (f := fun i => g i x) ?_ n
    exact ⟨∑' i, g i x, by rintro _ ⟨i,rfl⟩; exact hbound x i⟩
  have hφn (x : ℝ) : 0 ≤ φ x := (hg0 0 x).trans (hmajor 0 x)
  have hφm : Monotone φ :=
    fun _ y hxy => ciSup_le (fun n => (hgm n hxy).trans (hmajor n y))
  have habove (n : ℕ) (x : ℝ) (hx : L n ≤ x) : f n x ≤ φ x := by
    simpa only [g, indicator_of_mem (show x ∈ Ici (L n) from hx)] using hmajor n x
  refine ⟨φ, L, hφn, hφm, ?_, hLmono, hLtop, fun n => (hL n).1, habove, ?_⟩
  · let G (n : ℕ) (x : ℝ) := g n x / x ^ 2
    have hG (n : ℕ) : G n = (Ici (L n)).indicator (fun x => f n x / x ^ 2) := by
      funext x
      by_cases hx : x ∈ Ici (L n) <;> simp [G, g, hx]
    have hGi (n : ℕ) : Integrable (G n) := by
      rw [hG n]
      exact ((hi n).mono_set (Ici_subset_Ici.mpr (hL n).1)).integrable_indicator measurableSet_Ici
    have hGn (n : ℕ) (x : ℝ) : 0 ≤ G n x := div_nonneg (hg0 n x) (sq_nonneg x)
    have hmass (n : ℕ) : (∫⁻ x, ENNReal.ofReal (G n x)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hGi n) (Eventually.of_forall (hGn n)),
        hG n, integral_indicator measurableSet_Ici]
      exact ENNReal.ofReal_le_ofReal (hL n).2
    have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
      simpa only [pow_succ] using summable_geometric_two.mul_right (1 / 2 : ℝ)
    have hdom (x : ℝ) : ENNReal.ofReal (φ x / x ^ 2) ≤ ∑' n, ENNReal.ofReal (G n x) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hGn n x) ((hsum x).div_const (x ^ 2))]
      simp only [G, tsum_div_const]
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (ciSup_le (hbound x)) (sq_nonneg x))
    apply Integrable.integrableOn
    refine ⟨(hφm.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable, ?_⟩
    refine (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
      (fun x => div_nonneg (hφn x) (sq_nonneg x)))).2 ?_
    apply lt_of_le_of_lt (lintegral_mono hdom)
    rw [lintegral_tsum (fun n => (hGi n).aemeasurable.ennreal_ofReal)]
    refine lt_of_le_of_lt (tsum_le_tsum ?_) hgeo.tsum_ofReal_lt_top
    exact hmass
  · intro n x hx
    rcases le_total (L n) x with h | h
    · exact (habove n x h).trans (le_add_of_nonneg_right (hn n _ (hL n).1))
    · exact (hm n hx (hL n).1 h).trans (le_add_of_nonneg_left (hφn x))

/-- The single weight works simultaneously for every positive integer scale.
Each scale loses only an additive constant independent of frequency and order. -/
theorem dc_diagonal {M : ℕ → ℝ} (hM : DCSequence M)
    (hs : Summable (fun k => M k / M (k+1))) :
    ∃ φ : ℝ → ℝ, (∀ x ∈ Ici (1 : ℝ), 0 ≤ φ x) ∧ MonotoneOn φ (Ici 1) ∧
      IntegrableOn (fun x => φ x / x ^ 2) (Ici 1) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, ∀ x : ℝ, 1 ≤ x → psi M ((k : ℝ) * x) ≤ φ x + D) := by
  let f (n : ℕ) (x : ℝ) := psi M (((n+1 : ℕ) : ℝ) * x)
  have hn (n : ℕ) : 0 < ((n+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hp (n : ℕ) (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) : 0 < ((n+1 : ℕ) : ℝ) * x :=
    mul_pos (hn n) (zero_lt_one.trans_le hx)
  have hnonneg (n : ℕ) (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) : 0 ≤ f n x :=
    psi_nonneg hM.zero hM.pos hM.growth (hp n x hx)
  have hmono (n : ℕ) : MonotoneOn (f n) (Ici 1) :=
    fun x hx y hy hxy => psi_monotoneOn hM.pos hM.growth (hp n x hx) (hp n y hy)
      (mul_le_mul_of_nonneg_left hxy (hn n).le)
  have hi (n : ℕ) : IntegrableOn (fun x => f n x / x ^ 2) (Ici 1) :=
    (psi_scaled_integrable_iff hM.zero hM.pos hM.convex hM.growth (hn n)).2 hs
  obtain ⟨φ,L,hφ0,hφm,hφi,_,_,_,_,hφ⟩ := weight_diagonal hnonneg hmono hi
  refine ⟨φ,fun x _ => hφ0 x,hφm.monotoneOn _,hφi,?_⟩
  rintro (_|n) hk
  · exact (Nat.not_succ_le_zero 0 hk).elim
  · exact ⟨f n (L n),hφ n⟩

end Kirchhoff.Weights
