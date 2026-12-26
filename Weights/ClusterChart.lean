module

public import Weights.ClusterLowDelta
public import Weights.ClusterDelta

@[expose] public section

/-!
# Comparing two section inputs

A bound for each active coordinate may omit the low velocity. The
coefficient multiplying it depends on the active cardinality, the
weighted second moment and the crossing margin. It does not involve
the total number of passive labels. The prescribed positions need not
be identical.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {A : Finset ι} {L κ : ι → ℝ}
  {z y : ι → Pair} {low : ι} {d M : ℝ}
  {Ω : ι → Type*} [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]

def passiveGap (A : Finset ι) (L κ : ι → ℝ) (z y : ι → Pair) (h g : Curves Ω) :=
  (∑ j ∈ Aᶜ, L j * (‖z j‖ + ‖y j‖ + κ j) * ‖z j-y j‖) + ∑ j, ‖h j-g j‖

def activeFactor (A : Finset ι) (M : ℝ) := (A.card : ℝ) * (M+1)

theorem passiveGap_nonneg (A : Finset ι) (z y : ι → Pair) (h g : Curves Ω)
    (hκ : ∀ j, 0 ≤ κ j) (hL : ∀ j, 1 ≤ L j) : 0 ≤ passiveGap A L κ z y h g := by
  refine add_nonneg (sum_nonneg ?_) (sum_nonneg fun _ _ => norm_nonneg _)
  intro j _
  have hl := zero_le_one.trans (hL j)
  have hk := hκ j
  positivity

theorem pathGap_active (hκ : ∀ j, 0 ≤ κ j) (hL : ∀ j, 1 ≤ L j)
    (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M)
    (ha : ∀ j ∈ A, ‖z j-y j‖ ≤ d) (h g : Curves Ω) :
    pathGap L κ z y h g ≤ activeFactor A M * d + passiveGap A L κ z y h g := by
  unfold pathGap passiveGap
  rw [← sum_add_sum_compl A,← add_assoc (activeFactor A M * d)]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  calc
    _ ≤ ∑ _j ∈ A, (M+1) * d := by
      refine sum_le_sum ?_
      intro j hj
      have hk := hκ j
      have h1 := (mul_le_mul_of_nonneg_left
        (show ‖z j‖ + ‖y j‖ + κ j ≤ initialSize z y κ j by
          unfold initialSize
          linarith) (zero_le_one.trans (hL j))).trans (single_moment hm j)
      exact mul_le_mul h1 (ha j hj) (norm_nonneg _) ((mul_nonneg
        (zero_le_one.trans (hL j)) (by positivity)).trans h1)
    _ = _ := by rw [sum_const,nsmul_eq_mul,activeFactor,mul_assoc]

theorem passiveGap_trimmed (hl : low ∈ A) (L κ : ι → ℝ) (z y : ι → Pair) (h g : Curves Ω) :
    passiveGap A L κ (replaceV low z 0) (replaceV low y 0) h g =
      passiveGap A L κ z y h g := by
  unfold passiveGap
  refine congrArg (· + ∑ j, ‖h j-g j‖) (sum_congr rfl ?_)
  intro j hj
  have hn : j ≠ low := by
    rintro rfl
    exact (mem_compl.mp hj) hl
  simp [replaceV,hn]

omit [Fintype ι] in
theorem active_gap (ha : ∀ j ∈ A, ‖replaceV low z 0 j - replaceV low y 0 j‖ ≤ d)
    (j : ι) (hj : j ∈ A) : ‖z j-y j‖ ≤ d + |(z low).2 - (y low).2| := by
  have h := ha j hj
  have hd := (norm_nonneg _).trans h
  by_cases hh : j = low
  · subst j
    have hx : |(z low).1 - (y low).1| ≤ d := by
      simp only [replaceV,ite_true,Prod.norm_def,Prod.fst_sub,Real.norm_eq_abs] at h
      exact le_trans (le_max_left _ _) h
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (hx.trans (le_add_of_nonneg_right (abs_nonneg _))) (le_add_of_nonneg_left hd)
  simp only [replaceV,ite_eq_right hh] at h
  exact h.trans (le_add_of_nonneg_right (abs_nonneg _))

def chartFactor (A : Finset ι) (β M δ : ℝ) :=
  1 + activeFactor A M * (1 + velocityCost β M δ * (1 + activeFactor A M))

variable [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
  {h g : Curves Ω} {θ δ : ℝ}

def chartGap (A : Finset ι) (L κ : ι → ℝ) (β d : ℝ) (z y : ι → Pair) (h g : Curves Ω) :=
  |energy ν β z h - energy ν β y g| + d + passiveGap A L κ z y h g

theorem pathGap_chart (hl : low ∈ A)
    (ha : ∀ j ∈ A, ‖replaceV low z 0 j - replaceV low y 0 j‖ ≤ d)
    (hθ : θ^2 = 1) (hδ : 0 < δ)
    (hz : δ ≤ θ * ((z low).2 + meanV ν low h))
    (hy : 0 ≤ θ * ((y low).2 + meanV ν low g))
    (hh : ∀ j, ‖h j‖ ≤ κ j) (hg : ∀ j, ‖g j‖ ≤ κ j)
    (hL : ∀ j, 1 ≤ L j) (hM : 0 ≤ M)
    (hm : (∑ j, L j ^ 2 * initialSize z y κ j ^ 2) ≤ M) (β : ℝ) :
    pathGap L κ z y h g ≤ chartFactor A β M δ * chartGap ν A L κ β d z y h g := by
  have hd := (norm_nonneg _).trans (ha low hl)
  have hκ := fun j => (norm_nonneg _).trans (hh j)
  have hp := passiveGap_nonneg A z y h g hκ hL
  have hA : 0 ≤ activeFactor A M := by unfold activeFactor; positivity
  have hV : 0 ≤ velocityCost β M δ := by unfold velocityCost; positivity
  have hb := pathGap_active hκ hL (trimmed_moment low hκ hm) ha h g
  rw [passiveGap_trimmed hl] at hb
  have hfirst := pathGap_active hκ hL hm (active_gap ha) h g
  have hv := low_velocity_delta ν low hθ hδ hz hy hh hg hL hM hm β
  let Q := chartGap ν A L κ β d z y h g
  have hdQ : d ≤ Q := (le_add_of_nonneg_left (abs_nonneg _)).trans
    (le_add_of_nonneg_right hp)
  have hpQ : passiveGap A L κ z y h g ≤ Q := le_add_of_nonneg_left
    (add_nonneg (abs_nonneg _) hd)
  have he : |energy ν β z h - energy ν β y g| + baseDistance L κ low z y h g ≤
      (1 + activeFactor A M) * Q := by
    rw [add_mul 1,one_mul]
    unfold baseDistance
    linarith only [hb,hd,mul_le_mul_of_nonneg_left hdQ hA,
      show Q = |energy ν β z h - energy ν β y g| + d + passiveGap A L κ z y h g from rfl]
  have hg' := add_le_add hdQ (hv.trans (mul_le_mul_of_nonneg_left he hV))
  refine (hfirst.trans (add_le_add (mul_le_mul_of_nonneg_left hg' hA) hpQ)).trans_eq ?_
  change _ = chartFactor A β M δ * Q
  unfold chartFactor
  ring

end Kirchhoff.Weights.Cluster
