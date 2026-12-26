module

public import Damping.OsgoodStieltjes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# The generalized inverse and the Stieltjes substitution

The Osgood bound uses finite lower sums. Here we independently verify
the substitution formula, including when a level is attained on a
whole interval. The inverse always selects the left endpoint.
-/

noncomputable section
open Set MeasureTheory
namespace Damping.Osgood

variable {W n : ℝ → ℝ} {c x y : ℝ}

/-- Unbounded lower sums force unbounded levels. -/
theorem Diverges.cofinal (hd : Diverges W n) (hW : MonotoneOn W (Ici 1))
    (hn : MonotoneOn n (Ici 1)) (hn₁ : 0 < n 1) (A : ℝ) :
    ∃ x ≥ 1, A ≤ W x := by
  obtain ⟨p, N, hp₀, hp, hsum⟩ := hd ((A - W 1) / n 1)
  have hp₁ : ∀ i, 1 ≤ p i := fun i => hp₀ ▸ hp (Nat.zero_le i)
  have hle : (A - W 1) / n 1 <
      ∑ i ∈ Finset.range N, (W (p (i+1)) - W (p i)) / n 1 := by
    apply hsum.trans_le
    refine Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_left
      (sub_nonneg.mpr (hW (hp₁ i) (hp₁ (i+1)) (hp (Nat.le_succ i)))) hn₁ ?_)
    exact hn (mem_Ici.mpr le_rfl) (hp₁ _) (hp₁ _)
  rw [← Finset.sum_div, Finset.sum_range_sub (fun i => W (p i)), hp₀,
    div_lt_div_iff_of_pos_right hn₁] at hle
  exact ⟨p N, hp₁ N, by linarith only [hle]⟩

/-- Leftmost frequency where the scaled, shifted weight reaches a level. -/
def leftLevel (W : ℝ → ℝ) (c y : ℝ) : ℝ :=
  sInf {x : ℝ | 1 ≤ x ∧ y ≤ c * (W x - W 1)}

variable (hW : MonotoneOn W (Ici 1)) (hcont : ContinuousOn W (Ici 1))
  (hu : ∀ A : ℝ, ∃ x ≥ 1, A ≤ W x) (hc : 0 < c)

include hcont hu hc in
theorem leftLevel_mem (y : ℝ) :
    1 ≤ leftLevel W c y ∧ y ≤ c * (W (leftLevel W c y) - W 1) := by
  let s := {x : ℝ | 1 ≤ x ∧ y ≤ c * (W x - W 1)}
  have hf : ContinuousOn (fun x => c * (W x - W 1)) (Ici 1) :=
    continuousOn_const.mul (hcont.sub continuousOn_const)
  have hs : IsClosed s :=
    hf.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Ici (a := y))
  have hne : s.Nonempty := by
    obtain ⟨p, hp, h⟩ := hu (y / c + W 1)
    exact ⟨p, hp, (div_le_iff₀' hc).mp ((le_sub_iff_add_le).mpr h)⟩
  exact hs.csInf_mem hne (show BddBelow s from ⟨1, fun _ h => h.1⟩)

theorem leftLevel_min (hx : 1 ≤ x) (hy : y ≤ c * (W x - W 1)) :
    leftLevel W c y ≤ x :=
  csInf_le (show BddBelow {x : ℝ | 1 ≤ x ∧ y ≤ c * (W x - W 1)}
    from ⟨1, fun _ h => h.1⟩) ⟨hx, hy⟩

include hcont hu hc in
theorem leftLevel_monotone : Monotone (leftLevel W c) := by
  intro y z hyz
  have hz := leftLevel_mem hcont hu hc z
  exact leftLevel_min hz.1 (hyz.trans hz.2)

include hcont hu hc in
theorem leftLevel_eq (hy : 0 ≤ y) :
    c * (W (leftLevel W c y) - W 1) = y := by
  have h := leftLevel_mem hcont hu hc y
  have hf : ContinuousOn (fun x => c * (W x - W 1)) (Ici 1) :=
    continuousOn_const.mul (hcont.sub continuousOn_const)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc h.1
    (hf.mono Icc_subset_Ici_self) (show y ∈ Icc (c * (W 1 - W 1))
      (c * (W (leftLevel W c y) - W 1)) from ⟨by simpa using hy, h.2⟩)
  have hle : leftLevel W c y ≤ t := leftLevel_min ht.1 he.ge
  rw [le_antisymm hle ht.2]
  exact he

include hW hcont hu hc in
theorem leftLevel_le_iff (hy : 0 < y) (p : ℝ) :
    leftLevel W c y ≤ p ↔ y ≤ c * (W (max 1 p) - W 1) := by
  have h := leftLevel_mem hcont hu hc y
  rcases le_total 1 p with hp | hp
  · rw [max_eq_right hp]
    refine ⟨fun hle => h.2.trans ?_, leftLevel_min hp⟩
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hW h.1 hp hle) le_rfl) hc.le
  · rw [max_eq_left hp, sub_self, mul_zero]
    refine iff_of_false ?_ hy.not_ge
    intro hle
    have h1 := le_antisymm (hle.trans hp) h.1
    have h2 := h.2
    rw [h1, sub_self, mul_zero] at h2
    exact hy.not_ge h2

include hW hcont hu hc in
/-- The measure identity uses half-open intervals, so flat profiles
cause no change of variables at an inverse jump. -/
theorem leftLevel_map :
    Measure.map (leftLevel W c) (volume.restrict (Ioi 0)) =
      ENNReal.ofReal c • (highWeight hW hcont).measure := by
  let P (p : ℝ) := c * (W (max 1 p) - W 1)
  have hP (p : ℝ) : 0 ≤ P p :=
    mul_nonneg hc.le (sub_nonneg.mpr
      (hW (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_left _ _)) (le_max_left _ _)))
  have hf := (leftLevel_monotone hcont hu hc).measurable
  have hpre (a b : ℝ) :
      (leftLevel W c ⁻¹' Ioc a b) ∩ Ioi 0 = Ioc (P a) (P b) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨⟨ha, hb⟩, hy⟩
      exact ⟨lt_of_not_ge fun h => ha.not_ge ((leftLevel_le_iff hW hcont hu hc hy a).mpr h),
        (leftLevel_le_iff hW hcont hu hc hy b).mp hb⟩
    · rintro ⟨ha, hb⟩
      have hy := (hP a).trans_lt ha
      exact ⟨⟨lt_of_not_ge fun h => ha.not_ge ((leftLevel_le_iff hW hcont hu hc hy a).mp h),
        (leftLevel_le_iff hW hcont hu hc hy b).mpr hb⟩, hy⟩
  symm
  apply Measure.ext_of_Ioc'
  · intro a b _
    rw [smul_apply, smul_eq_mul, StieltjesFunction.measure_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  intro a b _
  rw [smul_apply, smul_eq_mul, StieltjesFunction.measure_Ioc,
    Measure.map_apply hf measurableSet_Ioc, Measure.restrict_apply (hf measurableSet_Ioc),
    hpre, Real.volume_Ioc, ← ENNReal.ofReal_mul hc.le]
  change ENNReal.ofReal (c * (W (max 1 b) - W (max 1 a))) = _
  unfold P
  congr 1
  ring

include hW hcont hu hc in
/-- Substitution at the leftmost frequency, for extended nonnegative
integrals. It requires no strict monotonicity or inverse derivative. -/
theorem leftLevel_substitution (hn : MonotoneOn n (Ici 1)) :
    (∫⁻ y in Ioi 0, ENNReal.ofReal (1 / n (leftLevel W c y))) =
      ENNReal.ofReal c * ∫⁻ x in Ici 1, ENNReal.ofReal (1 / n x)
        ∂(highWeight hW hcont).measure := by
  let f := fun x => ENNReal.ofReal (1 / n (max 1 x))
  have hn' : Monotone (fun x => n (max 1 x)) :=
    fun _ _ h => hn (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _))
      (max_le_max_left _ h)
  have hfm : Measurable f :=
    (measurable_const.div hn'.measurable).ennreal_ofReal
  have hp : leftLevel W c ⁻¹' Ici 1 = univ :=
    eq_univ_of_forall (fun y => (leftLevel_mem hcont hu hc y).1)
  have hm := (leftLevel_monotone hcont hu hc).measurable
  have he := setLIntegral_map (μ := volume.restrict (Ioi 0)) (s := Ici 1)
    measurableSet_Ici hfm hm
  rw [hp, Measure.restrict_univ, leftLevel_map hW hcont hu hc,
    setLIntegral_smul_measure, smul_eq_mul] at he
  calc
    _ = ∫⁻ y in Ioi 0, f (leftLevel W c y) := by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simp only [f, max_eq_right (leftLevel_mem hcont hu hc y).1]
    _ = _ := he.symm
    _ = _ := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      simp only [f, max_eq_right (mem_Ici.mp hx)]

include hW hcont hu hc in
/-- A flat interval may produce a genuine jump of the inverse.
The level itself is located at or before the left endpoint, while
every larger level lies strictly to the right of the interval. -/
theorem leftLevel_plateau {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hflat : W a = W b) :
    leftLevel W c (c * (W a - W 1)) ≤ a ∧
      ∀ z > c * (W a - W 1), b < leftLevel W c z := by
  refine ⟨leftLevel_min ha le_rfl, fun z hz => lt_of_not_ge ?_⟩
  have h₀ := (mul_nonneg hc.le (sub_nonneg.mpr
    (hW (mem_Ici.mpr le_rfl) ha ha))).trans_lt hz
  intro hle
  have hz' := (leftLevel_le_iff hW hcont hu hc h₀ b).mp hle
  rw [max_eq_right (ha.trans hab), ← hflat] at hz'
  exact hz.not_ge hz'

include hW hcont hc in
/-- In the divergent case the inverse exists at every nonnegative level
and the Stieltjes substitution applies to the original cutoff. -/
theorem Diverges.substitution (hd : Diverges W n)
    (hn : MonotoneOn n (Ici 1)) (hn₁ : 0 < n 1) :
    (∀ y ≥ 0, c * (W (leftLevel W c y) - W 1) = y) ∧
    (∫⁻ y in Ioi 0, ENNReal.ofReal (1 / n (leftLevel W c y))) =
      ENNReal.ofReal c * ∫⁻ x in Ici 1, ENNReal.ofReal (1 / n x)
        ∂(highWeight hW hcont).measure :=
  ⟨fun _ hy => leftLevel_eq hcont (hd.cofinal hW hn hn₁) hc hy,
   leftLevel_substitution hW hcont (hd.cofinal hW hn hn₁) hc hn⟩

end Damping.Osgood
