module

public import Damping.FrictionRegularity
public import Damping.Uniqueness

@[expose] public section

/-!
# Uniqueness and maximality in the original variables

Here both time intervals may be arbitrary intervals containing zero.
The competing strong path need only attain the terminal time, and has
no assumed smoothness beyond the graph-space class (4.3).
-/

noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace Damping.Friction

variable {ε T : ℝ} {J K : Set ℝ} {x y : StringSpace} {U W : ℝ → StringSpace}
  {u₀ v₀ : ℕ → ℝ} {u v w z : ℝ → ℕ → ℝ}

theorem physical_lipschitz (he : 0 < ε) :
    LipschitzWith ⟨1/ε, by positivity⟩ (fun s : ℝ => (1+s)/ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist ((1+a)/ε) ((1+b)/ε) ≤ 1/ε * dist a b
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos he]
  exact le_of_eq (by ring)

theorem Physical.unique (he : 0 < ε)
    (hu : Physical ε J u₀ v₀ u v) (hw : Physical ε K u₀ v₀ w z)
    (hJ : J.OrdConnected) (hK : K.OrdConnected) :
    ∀ t ∈ J ∩ K, 0 ≤ t → u t = w t ∧ v t = z t := by
  have h := Measure.ae_count_iff.mp (hu.2.2.unique hw.2.2
    (measurable_of_countable _) (fun n => Nat.cast_nonneg n) (fun _ => by positivity)
    (physical_lipschitz he).locallyLipschitz.locallyLipschitzOn
    (show (0:ℝ) < 1/ε by positivity)
    (fun _ hs => div_le_div_of_nonneg_right (le_add_of_nonneg_right hs) he.le) hJ hK)
  intro t ht ht₀
  exact ⟨funext fun n => (h n t ht ht₀).1, funext fun n => (h n t ht ht₀).2⟩

theorem IsStrong.toPhysical (he : 0 < ε)
    (h : IsStrong ε J x y U) (hJ : UniqueDiffOn ℝ J) :
    Physical ε J (sineCoord x) (sineCoord y) (coeff sineCoord U)
      (coeff sineCoord (derivWithin U J)) := by
  obtain ⟨D,A,hs⟩ := h.dirichlet hJ
  exact hs.toPhysical he

theorem IsStrong.unique (he : 0 < ε)
    (hu : IsStrong ε J x y U) (hw : IsStrong ε K x y W)
    (hJ : J.OrdConnected) (hK : K.OrdConnected)
    (hJ' : UniqueDiffOn ℝ J) (hK' : UniqueDiffOn ℝ K) :
    ∀ t ∈ J ∩ K, 0 ≤ t → U t = W t ∧ derivWithin U J t = derivWithin W K t := by
  intro t ht ht₀
  have h := (hu.toPhysical he hJ').unique he (hw.toPhysical he hK') hJ hK t ht ht₀
  exact ⟨sineCoord.injective (lp.ext h.1), sineCoord.injective (lp.ext h.2)⟩

theorem Physical.no_extension (he : 0 < ε)
    (hu : Physical ε (Ico 0 T) u₀ v₀ u v) (hb : Damping.String.Blowup T u v)
    (hJ : J.OrdConnected) (hT : T ∈ J) :
    ¬ ∃ w z, Physical ε J u₀ v₀ w z := by
  rintro ⟨w,z,hw⟩
  have hs : Ico 0 T ⊆ J := Ico_subset_Icc_self.trans (hJ.out hw.2.2.start hT)
  exact cannot_match hb hT hs hw.2.2
    (fun t ht => hu.unique he hw ordConnected_Ico hJ t ⟨ht,hs ht⟩ ht.1)

theorem Physical.no_strong_extension (he : 0 < ε)
    (hu : Physical ε (Ico 0 T) (sineCoord x) (sineCoord y) u v)
    (hb : Damping.String.Blowup T u v)
    (hJ : J.OrdConnected) (hJ' : UniqueDiffOn ℝ J) (hT : T ∈ J) :
    ¬ ∃ W, IsStrong ε J x y W := by
  rintro ⟨W,hw⟩
  exact hu.no_extension he hb hJ hT ⟨_,_,hw.toPhysical he hJ'⟩

end Damping.Friction
