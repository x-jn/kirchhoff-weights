module

public import Damping.UniquenessCoefficient
public import Damping.RegularityStrain
public import Damping.LocalModes
public import Damping.GlueDefs

@[expose] public section

/-!
# Uniqueness of the spectral solution

For each compact interval the squared coefficient error controls the
weighted difference energy. A single use of scalar comparison forces that
error to vanish. Linear uniqueness then identifies both components on
every spectral fibre outside one time-independent null set, including
when the frequency is zero.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ} {a b μ : ℝ}
  {J K : Set ℝ} {u₀ v₀ : Y → E} {u v w z : ℝ → Y → E}

/-- The derivative of the strain is bounded on every compact subinterval. -/
theorem IsSolution.lipschitz_strain_on (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) (hJ : J.OrdConnected)
    (hs : Icc a b ⊆ J) :
    ∃ k : ℝ≥0, LipschitzOnWith k (fun s => strain ν ω (u s)) (Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => strain ν ω (u s)) (strainRate ν ω (u t) (v t)) (Icc a b) t :=
    (h.hasDerivWithinAt_strain hJ hω₀ hω (hs ht)).mono hs
  have hc := (h.continuousOn_strainRate hω₀ hω).mono hs
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨⟨max M 0, le_max_right _ _⟩, ?_⟩
  apply (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun t => strainRate ν ω (u t) (v t)) hd
  intro t ht
  exact (hM t ht).trans (le_max_left _ _)

/-- Forward uniqueness for the Kirchhoff equation on two possibly different
intervals. There is one exceptional set in the spectrum for all times. -/
theorem IsSolution.unique (hu : IsSolution ν ω g m J a u₀ v₀ u v)
    (hw : IsSolution ν ω g m K a u₀ v₀ w z)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) (hg₀ : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (hJ : J.OrdConnected) (hK : K.OrdConnected) :
    ∀ᵐ y ∂ν, ∀ t ∈ J ∩ K, a ≤ t → u t y = w t y ∧ v t y = z t y := by
  filter_upwards [hu.modes, hw.modes] with y hy hy'
  intro t ht hat
  have hs : Icc a t ⊆ J := hJ.out hu.start ht.1
  have hs' : Icc a t ⊆ K := hK.out hw.start ht.2
  obtain ⟨k,hk⟩ := hu.lipschitz_strain_on hω hω₀ hJ hs
  obtain ⟨l,hl⟩ := hw.lipschitz_strain_on hω hω₀ hK hs'
  have heq := Uniqueness.coefficient_eq hu hw hω hω₀ hg₀ hm hμ hmμ hat hs hs' hk hl
  let c := fun s => m (strain ν ω (u s))
  have hc : ContinuousOn c (Icc a t) :=
    (hu.continuousOn_coefficient hJ hω₀ hω hm.continuousOn).mono hs
  have h' := Uniqueness.restrict_modal hy' hs'
  have hw' : IsModal (Icc a t) a (ω y) (g y) c (u₀ y) (v₀ y) (fun s => w s y)
      (fun s => z s y) := by
    refine ⟨h'.initialU, h'.initialV, h'.du, fun s hs₁ => ?_⟩
    dsimp only [c]
    rw [show m (strain ν ω (u s)) = m (strain ν ω (w s)) from heq hs₁]
    exact h'.dv s hs₁
  exact (Uniqueness.restrict_modal hy hs).unique hw' hc t (right_mem_Icc.mpr hat)

/-- The initial spectral representatives can be changed on a null set. -/
theorem IsSolution.change_initial {p q : Y → E}
    (hu : IsSolution ν ω g m J a u₀ v₀ u v)
    (hp : u₀ =ᵐ[ν] p) (hq : v₀ =ᵐ[ν] q) : IsSolution ν ω g m J a p q u v := by
  refine ⟨hu.start, hu.domain, hu.cont, ?_⟩
  filter_upwards [hu.modes, hp, hq] with y hy hpy hqy
  exact ⟨hy.initialU.trans hpy, hy.initialV.trans hqy, hy.du, hy.dv⟩

/-- Uniqueness applies to equal Hilbert-space data even when the two
representatives on the spectrum are different. -/
theorem IsSolution.unique_ae_data {p q : Y → E} (hu : IsSolution ν ω g m J a u₀ v₀ u v)
    (hw : IsSolution ν ω g m K a p q w z) (hp : u₀ =ᵐ[ν] p) (hq : v₀ =ᵐ[ν] q)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) (hg₀ : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (hJ : J.OrdConnected) (hK : K.OrdConnected) :
    ∀ᵐ y ∂ν, ∀ t ∈ J ∩ K, a ≤ t → u t y = w t y ∧ v t y = z t y :=
  (hu.change_initial hp hq).unique hw hω hω₀ hg₀ hm hμ hmμ hJ hK

/-- The compact-interval uniqueness input used to glue the maximal trajectory. -/
theorem uniqueClosed_of_equation (u₀ v₀ : Y → E)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) (hg₀ : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x) :
    UniqueClosed ν ω g m u₀ v₀ := by
  intro t u v w z hu hw
  filter_upwards [hu.unique hw hω hω₀ hg₀ hm hμ hmμ ordConnected_Icc ordConnected_Icc]
    with y hy s hs
  exact hy s ⟨hs, hs⟩ hs.1

end Damping.Local
