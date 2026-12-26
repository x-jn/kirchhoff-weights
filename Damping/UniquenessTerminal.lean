module

public import Damping.Uniqueness
public import Damping.UniquenessTail

@[expose] public section

/-!
# Uniqueness and nonextension at an escaping spectrum

Escaping energy rules out any solution in the graph class through the
endpoint, even if it is given with different representatives of the same
initial data. Nothing is assumed about weak continuations.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.Local

open SpectralTail

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Y]
  {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ} {a T μ : ℝ} {J : Set ℝ}
  {u₀ v₀ : Y → E} {u v w z : ℝ → Y → E}

theorem IsSolution.continuousOn_density (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) :
    ContinuousOn (fun s => ∫ y, density (ω y) (u s y) (v s y) ∂ν) J := by
  let F := fun s y => density (ω y) (u s y) (v s y)
  have hi (s : ℝ) (hs : s ∈ J) : Integrable (F s) ν := (h.domain s hs).weighted
  intro t ht
  refine Regularity.tendsto_integral_of_L1 ht hi
    (Regularity.tendsto_L1 (f := F) h hω₀ hω le_rfl ht zero_le_one
      (fun s hs => (hi s hs).aestronglyMeasurable) ?_ ?_)
  · filter_upwards [Regularity.continuous_xv h] with y hy
    exact continuousWithinAt_const.mul (((hy.1 t ht).norm.pow 2).add ((hy.2 t ht).norm.pow 2))
  · exact Eventually.of_forall fun s => Eventually.of_forall fun y => by
      unfold F
      rw [abs_of_nonneg (Regularity.density_nonneg (hω₀ y) _ _), one_mul]

theorem IsSolution.integrable_mass (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) (s : ℝ) (hs : s ∈ J) :
    Integrable (mass (fun y => ω y • u s y) (v s)) ν :=
  (Regularity.integrable_xsq (h.domain s hs) hω₀ hω).add
    (Regularity.integrable_vsq (h.domain s hs) hω₀)

/-- Divergence of the first moment follows from escaping mass alone,
without a hypothesis on higher moments. -/
theorem IsSolution.density_tendsto_of_escape
    (h : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y)
    (he : Escapes ν ω T (fun t y => ω y • u t y) v) :
    Tendsto (fun s => ∫ y, density (ω y) (u s y) (v s y) ∂ν) (𝓝[<] T) atTop := by
  obtain ⟨d, hd, high⟩ := he
  refine tendsto_atTop.mpr fun L => ?_
  let R := max 1 (L / d)
  have hR : 1 ≤ R := le_max_left _ _
  have hR₀ := zero_le_one.trans hR
  have hL : L ≤ R * d := (div_le_iff₀ hd).mp (le_max_right _ _)
  let S := {y | R ≤ ω y}
  have hS : MeasurableSet S := measurableSet_le measurable_const hω
  filter_upwards [Ico_mem_nhdsLT h.start.2, high R hR] with t ht hmass
  have hi := h.integrable_mass hω hω₀ t ht
  have hw := (h.domain t ht).weighted
  calc
    _ ≤ R * d := hL
    _ ≤ R * ∫ y in S, mass (fun z => ω z • u t z) (v t) y ∂ν :=
      mul_le_mul_of_nonneg_left hmass hR₀
    _ ≤ ∫ y in S, density (ω y) (u t y) (v t y) ∂ν := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hi.const_mul _).integrableOn hw.integrableOn hS ?_
      intro y hy
      have hr : R ≤ 1 + ω y := le_trans hy (le_add_of_nonneg_left zero_le_one)
      exact mul_le_mul_of_nonneg_right hr (mass_nonneg (fun z => ω z • u t z) (v t) y)
    _ ≤ _ := setIntegral_le_integral hw (Eventually.of_forall fun y =>
      Regularity.density_nonneg (hω₀ y) _ _)

/-- Exclusion of a competing graph-class solution with the same Cauchy
data through T. This criterion needs neither a gap nor positive damping. -/
theorem IsSolution.no_extension_of_escape {p q : Y → E}
    (h : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) (hg₀ : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (he : Escapes ν ω T (fun t y => ω y • u t y) v)
    (hp : u₀ =ᵐ[ν] p) (hq : v₀ =ᵐ[ν] q) (hJ : J.OrdConnected) (hT : T ∈ J) :
    ¬ IsSolution ν ω g m J 0 p q w z := by
  intro hw
  have hI : Ico 0 T ⊆ J := Ico_subset_Icc_self.trans (hJ.out hw.start hT)
  have ht : 𝓝[<] T ≤ 𝓝[J] T :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset (Ico_mem_nhdsLT h.start.2) hI))
  have heq := h.unique_ae_data hw hp hq hω hω₀ hg₀ hm hμ hmμ ordConnected_Ico hJ
  apply not_tendsto_atTop_of_tendsto_nhds
    (((hw.continuousOn_density hω hω₀) T hT).tendsto.mono_left ht)
  refine (h.density_tendsto_of_escape hω hω₀ he).congr' ?_
  filter_upwards [Ico_mem_nhdsLT h.start.2] with s hs
  apply integral_congr_ae
  filter_upwards [heq] with y hy
  obtain ⟨hu, hv⟩ := hy s ⟨hs, hI hs⟩ hs.1
  exact congrArg₂ (density (ω y)) hu hv

end Damping.Local
