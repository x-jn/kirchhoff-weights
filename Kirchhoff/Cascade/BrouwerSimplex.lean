module

public import Kirchhoff.Cascade.BrouwerDominant
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Brouwer's theorem on the finite standard simplex

Choose a label at each point where its image has at least the same
coordinate. A dominant set in a finite net is small, and every label
absent from it indexes a small coordinate. Uniform continuity therefore
gives approximate fixed points. Compactness removes the approximation.
-/

noncomputable section

open Finset Metric

namespace Kirchhoff.Cascade.Brouwer

/-- A compact set containing arbitrarily good approximate fixed points
of a continuous function contains an exact fixed point. -/
theorem fixed_of_approx {E : Type*} [MetricSpace E] {s : Set E} (hs : IsCompact s)
    (hne : s.Nonempty) {f : E → E} (hf : ContinuousOn f s)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ x ∈ s, dist x (f x) < ε) :
    ∃ x ∈ s, f x = x := by
  have hdist : ContinuousOn (fun x => dist x (f x)) s :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.dist hf.domRestrict)
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hne hdist
  refine ⟨x, hx, ?_⟩
  by_contra h
  obtain ⟨y, hy, hlt⟩ := ha _ (dist_pos.mpr (Ne.symm h))
  exact hlt.not_ge (hmin hy)

/-- A finite net with centres in the original set. -/
theorem net {E : Type*} [MetricSpace E] {s : Set E} (hs : IsCompact s)
    (hne : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Set E, t.Finite ∧ t.Nonempty ∧ t ⊆ s ∧ ∀ x ∈ s, ∃ y : t, dist x y.val < ε := by
  obtain ⟨t, hts, ht, hcover⟩ := hs.finite_cover_balls he
  have h : ∀ x ∈ s, ∃ y : t, dist x y.val < ε := by
    intro x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcover hx)
    obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y, hyt⟩, mem_ball.mp hxy⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, _⟩ := h x hx
  exact ⟨t, ht, ⟨_, y.property⟩, hts, h⟩

/-- The simplex as a subset of a finite product. -/
def simplexSet (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem simplexSet_compact (I : Type*) [Fintype I] : IsCompact (simplexSet I) := by
  have hc := isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous
  rw [Convexity.StdSimplex.range_toFun_comp_weights] at hc
  convert! hc using 1
  ext x
  simp [simplexSet]

variable {I : Type*} [Fintype I] [Nonempty I]

private theorem simplex_nonempty : (simplexSet I).Nonempty := by
  classical
  let i := Classical.arbitrary I
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_⟩
  · intro j
    change 0 ≤ (if i = j then (1 : ℝ) else 0)
    split
    · exact zero_le_one
    · exact le_rfl
  · simp

/-- For each label, either the corresponding coordinate of a single
point is small or a nearby point bears that label. -/
theorem small_star (c : simplexSet I → I) {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ simplexSet I, ∀ i, x i < η ∨
      ∃ y : simplexSet I, c y = i ∧ dist x y.val < η := by
  classical
  let n := (Fintype.card I : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨t, ht, htne, hts, hcov⟩ :=
    net (simplexSet_compact I) simplex_nonempty (div_pos hη hn)
  let _ := ht.fintype
  let _ : Nonempty t := htne.to_subtype
  let w (x : t) := x.val
  have hw (x : t) : w x ∈ simplexSet I := hts x.property
  let k (x : t) := c ⟨w x, hw x⟩
  obtain ⟨s, hs⟩ := dominant w k
  obtain ⟨x, hx, _⟩ := hs (Classical.arbitrary t)
  -- Use the minimum in a represented coordinate and zero otherwise.
  choose u hu using fun i : I => exists_min_image s (fun z => w z i) ⟨x, hx⟩
  let a (i : I) := if i ∈ s.image k then w (u i) i else 0
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    unfold a
    split
    · exact (hw _).1 i
    · exact le_rfl
  have hle : ∀ z ∈ s, ∀ i, a i ≤ w z i := by
    intro z hz i
    unfold a
    split
    · exact (hu i).2 z hz
    · exact (hw z).1 i
  have hsum : ∑ i, a i ≤ 1 := (sum_le_sum (fun i _ => hle x hx i)).trans_eq (hw x).2
  -- Distribute the remaining mass equally, then approximate that point
  -- by a net point. Dominance bounds the added mass in one coordinate.
  let α := (1 - ∑ i, a i) / n
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hsum) hn.le
  have hmul : n * α = 1 - ∑ i, a i := mul_div_cancel₀ _ hn.ne'
  have hpoint : (fun i => a i + α) ∈ simplexSet I := by
    refine ⟨fun i => add_nonneg (ha i) hα, ?_⟩
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    change ∑ i, a i + n * α = 1
    linarith
  obtain ⟨q, hq⟩ := hcov _ hpoint
  obtain ⟨y, hy, hyq⟩ := hs q
  have htotal : 1 - ∑ i, a i < η := by
    have hdist := lt_of_le_of_lt (dist_le_pi_dist _ _ (k y)) hq
    rw [Real.dist_eq] at hdist
    have haeq : a (k y) = w (u (k y)) (k y) := by
      exact ite_eq_left (mem_image_of_mem _ hy)
    have hqle : w q (k y) ≤ a (k y) := haeq.symm ▸ hyq _ (hu (k y)).1
    have hl := (abs_lt.mp hdist).2
    change a (k y) + α - w q (k y) < η / n at hl
    have hlt : α < η / n := by linarith
    rw [← hmul, mul_comm n]
    exact (lt_div_iff₀ hn).mp hlt
  have hclose : ∀ z ∈ s, ∀ i, w z i - a i < η := by
    intro z hz i
    have h1 := single_le_sum (f := fun j => w z j - a j)
      (fun j _ => sub_nonneg.mpr (hle z hz j)) (mem_univ i)
    rw [sum_sub_distrib, (hw z).2] at h1
    exact lt_of_le_of_lt h1 htotal
  refine ⟨w x, hw x, ?_⟩
  intro i
  by_cases hi : i ∈ s.image k
  · obtain ⟨z, hz, hzi⟩ := mem_image.mp hi
    refine .inr ⟨⟨w z, hw z⟩, hzi, (dist_pi_lt_iff hη).mpr ?_⟩
    intro j
    rw [Real.dist_eq, abs_lt]
    change -η < w x j - w z j ∧ w x j - w z j < η
    constructor <;> linarith [hclose x hx j, hclose z hz j, hle x hx j, hle z hz j]
  · have h := hclose x hx i
    rw [show a i = 0 from ite_eq_right hi, sub_zero] at h
    exact .inl h

/-- Control all positive coordinate deficits at one point. -/
theorem deficits {f : (I → ℝ) → I → ℝ}
    (hf : ContinuousOn f (simplexSet I))
    (hm : Set.MapsTo f (simplexSet I) (simplexSet I))
    {ε : ℝ} (he : 0 < ε) :
    ∃ x ∈ simplexSet I, ∀ i, x i - f x i < ε := by
  let g (x : I → ℝ) := x - f x
  have hgc : ContinuousOn g (simplexSet I) := continuousOn_id.sub hf
  obtain ⟨δ, hδ, huc⟩ := uniformContinuousOn_iff.mp
    ((simplexSet_compact I).uniformContinuousOn_of_continuous hgc) ε he
  have hlabel : ∀ x : simplexSet I, ∃ i, x.val i ≤ f x.val i := by
    intro x
    obtain ⟨i, _, hi⟩ := exists_le_of_sum_le (f := x.val) (g := f x.val)
      univ_nonempty (le_of_eq (x.property.2.trans (hm x.property).2.symm))
    exact ⟨i, hi⟩
  choose c hc using hlabel
  obtain ⟨x, hx, hstar⟩ := small_star c (lt_min he hδ)
  refine ⟨x, hx, ?_⟩
  intro i
  rcases hstar i with hi | ⟨y, hcy, hxy⟩
  · exact lt_of_le_of_lt (sub_le_self _ ((hm hx).1 i)) (lt_min_iff.mp hi).1
  · subst i
    have h := lt_of_le_of_lt (dist_le_pi_dist _ _ (c y))
      (huc x hx y.val y.property (lt_min_iff.mp hxy).2)
    rw [Real.dist_eq] at h
    have hl := (abs_lt.mp h).2
    change x (c y) - f x (c y) - (y.val (c y) - f y.val (c y)) < ε at hl
    linarith [hc y]

/-- Brouwer's fixed point theorem on a finite, nonempty standard simplex. -/
theorem simplex {f : (I → ℝ) → I → ℝ}
    (hf : ContinuousOn f (simplexSet I))
    (hm : Set.MapsTo f (simplexSet I) (simplexSet I)) :
    ∃ x ∈ simplexSet I, f x = x := by
  apply fixed_of_approx (simplexSet_compact I) simplex_nonempty hf
  intro r hr
  let n := (Fintype.card I : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let ε := r / (n + 1)
  have hn1 : 0 < n + 1 := by linarith
  have he : 0 < ε := div_pos hr hn1
  have heq : n * ε + ε = r := by rw [← add_one_mul]; exact mul_div_cancel₀ _ hn1.ne'
  obtain ⟨x, hx, h⟩ := deficits hf hm he
  refine ⟨x, hx, (dist_pi_lt_iff hr).mpr ?_⟩
  intro i
  have hi := single_le_sum (f := fun j => f x j - x j + ε)
    (fun j _ => by linarith [h j]) (mem_univ i)
  rw [sum_add_distrib, sum_sub_distrib, (hm hx).2, hx.2, sum_const, card_univ,
    nsmul_eq_mul] at hi
  change f x i - x i + ε ≤ 1 - 1 + n * ε at hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h i, mul_pos hn he]

end Kirchhoff.Cascade.Brouwer
