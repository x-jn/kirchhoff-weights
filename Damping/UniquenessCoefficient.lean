module

public import Damping.UniquenessModal
public import Damping.UniquenessPrimitive
public import Damping.RegularityStrain

@[expose] public section

/-!
# Closing the coefficient comparison

The low-order energy bound gives a bound on the square of the strain
difference by a constant times the primitive of the squared coefficient
difference. All real-valued integrals used here have integrability proofs.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal

namespace Damping.Local.Uniqueness

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Y]
  {ν : Measure Y} {ω g : Y → ℝ} {m c d : ℝ → ℝ} {a b μ : ℝ}
  {J J' : Set ℝ} {u₀ v₀ : Y → E} {u v w z : ℝ → Y → E}
  {K L : ℝ≥0}

theorem common_constants (hm : LocallyLipschitzOn (Ici 0) m)
    (hc : LipschitzOnWith K c (Icc a b)) (hd : LipschitzOnWith L d (Icc a b))
    (hc₀ : ∀ s ∈ Icc a b, 0 ≤ c s) (hd₀ : ∀ s ∈ Icc a b, 0 ≤ d s) :
    ∃ P : ℝ≥0, LipschitzOnWith (P * K) (m ∘ c) (Icc a b) ∧
      LipschitzOnWith (P * L) (m ∘ d) (Icc a b) ∧
      ∀ t ∈ Icc a b, |m (c t) - m (d t)| ≤ (P : ℝ) * |c t - d t| := by
  let J := Icc a b
  let S := (c '' J) ∪ (d '' J)
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hc.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hd.continuousOn)
  have hsub : S ⊆ Ici 0 := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hc₀ s hs
    · exact hd₀ s hs
  obtain ⟨P, hP⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS (hm.mono hsub)
  have hu : MapsTo c J S := fun t ht => Or.inl ⟨t, ht, rfl⟩
  have hw : MapsTo d J S := fun t ht => Or.inr ⟨t, ht, rfl⟩
  refine ⟨P, hP.comp hc hu, hP.comp hd hw, fun t ht => ?_⟩
  simpa only [Real.dist_eq] using hP.dist_le_mul _ (hu ht) _ (hw ht)

/-- Comparing the scalar coefficients on a common compact subinterval.
This is the only step coupling different spectral fibres. -/
theorem coefficient_eq (hu : IsSolution ν ω g m J a u₀ v₀ u v)
    (hw : IsSolution ν ω g m J' a u₀ v₀ w z)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (hab : a ≤ b) (hJ : Icc a b ⊆ J) (hJ' : Icc a b ⊆ J')
    (hS : LipschitzOnWith K (fun s => strain ν ω (u s)) (Icc a b))
    (hT : LipschitzOnWith L (fun s => strain ν ω (w s)) (Icc a b)) :
    EqOn (fun s => m (strain ν ω (u s))) (fun s => m (strain ν ω (w s))) (Icc a b) := by
  let S := fun s => strain ν ω (u s)
  let T := fun s => strain ν ω (w s)
  let c := m ∘ S
  let d := m ∘ T
  have hS₀ (s : ℝ) : 0 ≤ S s := integral_nonneg (fun _ => sq_nonneg _)
  have hT₀ (s : ℝ) : 0 ≤ T s := integral_nonneg (fun _ => sq_nonneg _)
  obtain ⟨P, hc, hd, hcd⟩ := common_constants hm hS hT
    (fun t _ => hS₀ t) (fun t _ => hT₀ t)
  have hcμ (s : ℝ) (_ : s ∈ Icc a b) : μ ≤ c s := hmμ _ (hS₀ s)
  have hdμ (s : ℝ) (_ : s ∈ Icc a b) : μ ≤ d s := hmμ _ (hT₀ s)
  obtain ⟨F, hF₀, hcF, hmF, hdF⟩ :=
    sq_primitive hab hc.continuousOn hd.continuousOn
  let Q := fun y => density (ω y) (u₀ y) (v₀ y)
  have hQ : Integrable Q ν := by
    apply (hu.domain a hu.start).weighted.congr
    filter_upwards [hu.modes] with y hy
    change density (ω y) (u a y) (v a y) = density (ω y) (u₀ y) (v₀ y)
    exact congrArg₂ (density (ω y)) hy.initialU hy.initialV
  have hQ₀ (y : Y) : 0 ≤ Q y := by
    have := hω₀ y
    unfold Q density
    positivity
  let B := max (cap μ (c a) (P * K) a b) (cap μ (d a) (P * L) a b)
  have hB : 0 ≤ B := by
    apply le_trans _ (le_max_left _ _)
    have hp := hμ.le.trans (hcμ a (left_mem_Icc.mpr hab))
    unfold cap
    positivity
  let M := B * amp μ (P * K) a b
  have hM : 0 ≤ M := by unfold M amp; positivity
  let R := 4 * B * M / μ
  have hR : 0 ≤ R := by unfold R; positivity
  let C := (P : ℝ) ^ 2 * R * (∫ y, Q y ∂ν) ^ 2
  change EqOn c d (Icc a b)
  apply eqOn_of_sq_bound (M := C) hF₀ hcF hmF hdF
  intro t ht
  have hF : 0 ≤ F t := by
    rw [← hF₀]
    exact hmF (left_mem_Icc.mpr hab) ht ht.1
  have hstrain : (S t - T t) ^ 2 ≤ (R * F t) * (∫ y, Q y ∂ν) ^ 2 := by
    have hI := Regularity.integrable_xsq (hu.domain t (hJ ht)) hω₀ hω
    have hI' := Regularity.integrable_xsq (hw.domain t (hJ' ht)) hω₀ hω
    dsimp only [S, T, strain]
    rw [← integral_sub hI hI']
    apply integral_sq_bound (hI.sub hI') hQ (Eventually.of_forall hQ₀) (mul_nonneg hR hF)
    filter_upwards [hu.modes, hw.modes] with y hy hy'
    have hu' := restrict_modal hy hJ
    have hw' := restrict_modal hy' hJ'
    have huc (s : ℝ) (hs : s ∈ Icc a b) := weighted_displacement hu' (hω₀ y) (hg y) hμ hc hcμ (le_max_left _ _ :
      cap μ (c a) (P * K) a b ≤ B) hs
    have hwc (s : ℝ) (hs : s ∈ Icc a b) := weighted_displacement hw' (hω₀ y) (hg y) hμ hd hdμ (le_max_right _ _ :
      cap μ (d a) (P * L) a b ≤ B) hs
    have hlow := low_bound hu' hw' (hω₀ y) (hg y) hμ hc hcμ hB (hQ₀ y)
      hwc hF₀ hcF hmF hdF ht
    exact strain_gap (hω₀ y) hμ (hcμ t ht) (huc t ht) (hwc t ht) hlow
  have hl := pow_le_pow_left₀ (abs_nonneg _) (hcd t ht) 2
  rw [sq_abs, mul_pow, sq_abs] at hl
  calc
    _ ≤ (P : ℝ) ^ 2 * (S t - T t) ^ 2 := hl
    _ ≤ _ := mul_le_mul_of_nonneg_left hstrain (sq_nonneg _)
    _ = C * F t := by unfold C; ring

end Damping.Local.Uniqueness
