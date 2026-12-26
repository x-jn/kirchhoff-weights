module

public import Weights.DomainTests
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Small balls in a chart with a continuous positive volume density

The ambient measure need not be locally finite outside the chart. The
restrictions to the open sets where the density is bounded above are
locally finite on the whole coordinate space. This permits differentiation
on a single countable covering, independent of any kernels.
-/

noncomputable section
namespace Kirchhoff.Weights.Domains.Chart.Narrow

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

variable {d : ℕ} {ν : Measure (Space d)} {U : Set (Space d)} {ρ : Space d → ℝ}
    {x : Space d} {r C B A : ℝ}

def core (U : Set (Space d)) (ρ : Space d → ℝ) (A : ℝ) :=
  U ∩ ρ ⁻¹' Ioo 0 A

theorem isOpen_core (hU : IsOpen U) (hc : ContinuousOn ρ U) (A : ℝ) :
    IsOpen (core U ρ A) :=
  hc.isOpen_inter_preimage hU isOpen_Ioo

theorem restrict_density (hν : ν.restrict U =
    (volume.restrict U).withDensity (fun y => ENNReal.ofReal (ρ y)))
    {W : Set (Space d)} (hw : MeasurableSet W) (hi : W ⊆ U) :
    ν.restrict W = (volume.restrict W).withDensity (fun y => ENNReal.ofReal (ρ y)) := by
  rw [← Measure.restrict_restrict_of_subset (μ := ν) hi, hν, restrict_withDensity hw,
    Measure.restrict_restrict_of_subset hi]

theorem restrict_core_le (hU : IsOpen U) (hc : ContinuousOn ρ U)
    (hν : ν.restrict U = (volume.restrict U).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (A : ℝ) : ν.restrict (core U ρ A) ≤ ENNReal.ofReal A • volume := by
  have hs := (isOpen_core hU hc A).measurableSet
  rw [restrict_density hν hs inter_subset_left]
  calc
    _ ≤ (volume.restrict (core U ρ A)).withDensity (fun _ => ENNReal.ofReal A) :=
      withDensity_mono ((ae_restrict_mem hs).mono fun _ h => ENNReal.ofReal_le_ofReal h.2.2.le)
    _ ≤ _ := by
      rw [withDensity_const]
      refine Measure.le_iff'.2 fun s => ?_
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Measure.restrict_apply_le _ _) bot_le

theorem locallyFinite_of_le (hle : ν ≤ ENNReal.ofReal A • volume) :
    IsLocallyFiniteMeasure ν := by
  let _ : IsLocallyFiniteMeasure (ENNReal.ofReal A • (volume : Measure (Space d))) :=
    Measure.isLocallyFiniteMeasure_smul volume ENNReal.ofReal_ne_top
  exact Measure.isLocallyFiniteMeasure_of_le hle

theorem scale_tendsto (hC : 0 < C) :
    Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [id_eq, mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Ioi (0:ℝ)) tendsto_id).const_mul C
  · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hC hr

theorem eventually_subset (hU : IsOpen U) (hx : x ∈ U) (hC : 0 < C) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x (C*r) ⊆ U := by
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  filter_upwards [(scale_tendsto hC).eventually (Ioo_mem_nhdsGT hδ)] with r hr
  exact (closedBall_subset_closedBall hr.2.le).trans hs

theorem integral_eq {K : Space d → ℝ}
    (hs : ∀ y, C*r ≤ ‖y-x‖ → K y = 0) (hi : closedBall x (C*r) ⊆ U)
    (f : Space d → ℝ) :
    (∫ y, K y * f y ∂ν.restrict U) = ∫ y, K y * f y ∂ν := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have h : y ∉ closedBall x (C*r) := fun h => hy (hi h)
  rw [mem_closedBall, dist_eq_norm] at h
  rw [hs y (le_of_not_ge h), zero_mul]

theorem mass_eq {K : Space d → ℝ}
    (hs : ∀ y, C*r ≤ ‖y-x‖ → K y = 0) (hi : closedBall x (C*r) ⊆ U) :
    (∫ y, K y ∂ν.restrict U) = ∫ y, K y ∂ν := by
  simpa only [mul_one] using integral_eq (ν := ν) hs hi (fun _ => 1)

theorem compact {K : Space d → ℝ} (hs : ∀ y, C*r ≤ ‖y-x‖ → K y = 0) :
    HasCompactSupport K := by
  apply HasCompactSupport.intro (isCompact_closedBall x (C*r))
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  exact hs y (le_of_not_ge hy)

def unitVolume (d : ℕ) := volume.real (closedBall (0 : Space d) 1)

theorem unitVolume_pos (d : ℕ) : 0 < unitVolume d :=
  ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne

theorem scale_volume (x : Space d) (hC : 0 < C) (hr : 0 < r) (A B : ℝ) :
    B * (r^d)⁻¹ * (A * volume.real (closedBall x (C*r))) =
      B * A * C^d * unitVolume d := by
  rw [Measure.addHaar_real_closedBall' volume x (mul_pos hC hr).le,
    finrank_euclideanSpace_fin, mul_pow, unitVolume]
  field_simp

theorem scale_bound (hle : ν ≤ ENNReal.ofReal A • volume)
    (hA : 0 ≤ A) (x : Space d) (hC : 0 < C) (hr : 0 < r) (hB : 0 < B) :
    B * (r^d)⁻¹ * ν.real (closedBall x (C*r)) ≤ B * A * C^d * unitVolume d := by
  rw [← scale_volume x hC hr A B]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := hle (closedBall x (C*r))
  rw [smul_apply, smul_eq_mul] at h
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_closedBall_lt_top.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] at hh
  exact hh

theorem density_lower (hν : ν.restrict U =
    (volume.restrict U).withDensity (fun y => ENNReal.ofReal (ρ y)))
    {W : Set (Space d)} (hw : MeasurableSet W) (hi : W ⊆ U)
    (hfin : ν W ≠ ∞) (hA : 0 ≤ A) (halo : ∀ y ∈ W, A ≤ ρ y) :
    A * volume.real W ≤ ν.real W := by
  have h : (volume.restrict W).withDensity (fun _ => ENNReal.ofReal A) ≤ ν.restrict W := by
    rw [restrict_density hν hw hi]
    exact withDensity_mono ((ae_restrict_mem hw).mono fun y hy =>
      ENNReal.ofReal_le_ofReal (halo y hy))
  rw [withDensity_const] at h
  have h' := h W
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_self,
    Measure.restrict_apply_self] at h'
  have hh := ENNReal.toReal_mono hfin h'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] at hh
  exact hh

end Kirchhoff.Weights.Domains.Chart.Narrow

/-!
# Recovery by general narrow kernels in a coordinate chart

The Lebesgue point is chosen before the family of kernels or its constants.
The error estimate allows signed and nonradial kernels with varying mass.
The companion bounds treat the absolute mass and a nonnegative kernel
bounded below on an inner ball.
-/

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Set Filter Metric Narrow
open scoped Topology ENNReal

variable {d : ℕ} {ν : Measure (Space d)} {U : Set (Space d)} {ρ : Space d → ℝ}
    {x : Space d} {r C B A : ℝ}

/-- Both integrals in the recovery formula are genuine for all sufficiently
small radii. Local compact support suffices here. -/
theorem kernel_eventually_integrable (hU : IsOpen U) (hc : ContinuousOn ρ U)
    (hp : ∀ x ∈ U, 0 < ρ x)
    (hν : ν.restrict U = (volume.restrict U).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (u : Lp ℝ 2 ν) {x : Space d} (hx : x ∈ U) (K : ℝ → Space d → ℝ) (C : ℝ)
    (hC : 0 < C)
    (hK : ∀ᶠ r in 𝓝[>] 0, Continuous (K r) ∧ ∀ y, C*r ≤ ‖y-x‖ → K r y = 0) :
    ∀ᶠ r in 𝓝[>] 0, Integrable (K r) ν ∧ Integrable (fun y => K r y * u y) ν := by
  let A := ρ x + 1
  have hle := restrict_core_le hU hc hν A
  let _ := locallyFinite_of_le hle
  have hx' : x ∈ core U ρ A := ⟨hx, hp _ hx, lt_add_one _⟩
  have hu : LocallyIntegrable (u : Space d → ℝ) (ν.restrict (core U ρ A)) :=
    ((Lp.memLp u).restrict _).locallyIntegrable (by norm_num)
  filter_upwards [hK, eventually_subset (isOpen_core hU hc A) hx' hC] with r hk hi
  have hz (y : Space d) (hy : y ∉ core U ρ A) : K r y = 0 := by
    have h : y ∉ closedBall x (C*r) := fun h => hy (hi h)
    rw [mem_closedBall, dist_eq_norm] at h
    exact hk.2 y (le_of_not_ge h)
  have hcomp := Narrow.compact hk.2
  have hI : IntegrableOn (K r) (core U ρ A) ν := hk.1.integrable_of_hasCompactSupport hcomp
  have hJ : IntegrableOn (fun y => K r y * u y) (core U ρ A) ν :=
    hu.integrable_smul_left_of_hasCompactSupport hk.1 hcomp
  exact ⟨hI.integrable_of_forall_notMem_eq_zero hz,
    hJ.integrable_of_forall_notMem_eq_zero fun y hy => by rw [hz y hy, zero_mul]⟩

private theorem kernel_error_bound [IsLocallyFiniteMeasure ν]
    (hle : ν ≤ ENNReal.ofReal A • volume) (hA : 0 ≤ A)
    (hC : 0 < C) (hB : 0 < B) (hr : 0 < r)
    {u : Space d → ℝ} (hu : LocallyIntegrable u ν)
    {K : Space d → ℝ} (hc : Continuous K)
    (hb : ∀ y, |K y| ≤ B * (r^d)⁻¹)
    (hs : ∀ y, C*r ≤ ‖y-x‖ → K y = 0) :
    ‖(∫ y, K y * u y ∂ν) - (∫ y, K y ∂ν) * u x‖ ≤
      B * A * C^d * unitVolume d * (⨍ y in closedBall x (C*r), ‖u y - u x‖ ∂ν) := by
  have hK := Narrow.compact hs
  have hi : Integrable (fun y => K y * u y) ν :=
    hu.integrable_smul_left_of_hasCompactSupport hc hK
  have hj : Integrable (fun y => K y * u x) ν :=
    (hc.integrable_of_hasCompactSupport hK).mul_const _
  rw [← integral_mul_const, ← integral_sub hi hj]
  simp_rw [← mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hz : ∀ y ∉ closedBall x (C*r), ‖K y * (u y - u x)‖ = 0 := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [hs y (le_of_not_ge hy), zero_mul, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hfi := hu.integrableOn_isCompact (isCompact_closedBall x (C*r))
  have hci := (locallyIntegrable_const (μ := ν) (u x)).integrableOn_isCompact
    (isCompact_closedBall x (C*r))
  calc
    _ ≤ ∫ y in closedBall x (C*r), B * (r^d)⁻¹ * ‖u y - u x‖ ∂ν := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((Integrable.sub hfi hci).norm.const_mul _) (Eventually.of_forall fun y => ?_)
      change ‖K y * (u y - u x)‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, ← measure_smul_setAverage _ measure_closedBall_lt_top.ne,
        smul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (scale_bound hle hA x hC hr hB)
        (average_nonneg (fun _ => norm_nonneg _))

private theorem ae_kernel_error_tendsto_aux (hA : 0 ≤ A)
    (hle : ν.restrict U ≤ ENNReal.ofReal A • volume) (hU : IsOpen U) (u : Lp ℝ 2 ν) :
    ∀ᵐ x ∂ν, x ∈ U → ∀ (K : ℝ → Space d → ℝ) (C B : ℝ), 0 < C → 0 < B →
      (∀ᶠ r in 𝓝[>] 0, Continuous (K r) ∧ (∀ y, |K r y| ≤ B * (r^d)⁻¹) ∧
        ∀ y, C*r ≤ ‖y-x‖ → K r y = 0) →
      Tendsto (fun r => (∫ y, K r y * u y ∂ν) - (∫ y, K r y ∂ν) * u x)
        (𝓝[>] 0) (𝓝 0) := by
  let _ := locallyFinite_of_le hle
  have hu : LocallyIntegrable (u : Space d → ℝ) (ν.restrict U) :=
    ((Lp.memLp u).restrict U).locallyIntegrable (by norm_num)
  have h := (Besicovitch.vitaliFamily (ν.restrict U)).ae_tendsto_average_norm_sub hu
  filter_upwards [ae_imp_of_ae_restrict h] with x hx hxU K C B hC hB hK
  have hav : Tendsto
      (fun r => ⨍ y in closedBall x (C*r), ‖u y - u x‖ ∂ν.restrict U)
      (𝓝[>] 0) (𝓝 0) :=
    (hx hxU).comp ((Besicovitch.tendsto_filterAt (ν.restrict U) x).comp (scale_tendsto hC))
  have hlim := hav.const_mul (B * A * C^d * unitVolume d)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin, hK, eventually_subset hU hxU hC] with r hr hk hi
  rw [← Narrow.integral_eq hk.2.2 hi u, ← Narrow.mass_eq hk.2.2 hi]
  exact kernel_error_bound hle hA hC hB hr hu hk.1 hk.2.1 hk.2.2

/-- A single exceptional set works for every choice of signed kernels. -/
theorem ae_kernel_error_tendsto (hU : IsOpen U) (hc : ContinuousOn ρ U)
    (hp : ∀ x ∈ U, 0 < ρ x)
    (hν : ν.restrict U = (volume.restrict U).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (u : Lp ℝ 2 ν) :
    ∀ᵐ x ∂ν, x ∈ U → ∀ (K : ℝ → Space d → ℝ) (C B : ℝ), 0 < C → 0 < B →
      (∀ᶠ r in 𝓝[>] 0, Continuous (K r) ∧ (∀ y, |K r y| ≤ B * (r^d)⁻¹) ∧
        ∀ y, C*r ≤ ‖y-x‖ → K r y = 0) →
      Tendsto (fun r => (∫ y, K r y * u y ∂ν) - (∫ y, K r y ∂ν) * u x)
        (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    ae_kernel_error_tendsto_aux (Nat.cast_nonneg n) (restrict_core_le hU hc hν n)
      (isOpen_core hU hc n) u] with x hx hxU
  obtain ⟨n,hn⟩ := exists_nat_gt (ρ x)
  exact hx n ⟨hxU, hp x hxU, hn⟩

/-- Signed kernels satisfying the pointwise bound have bounded mass. -/
theorem kernel_mass_eventually_le (hU : IsOpen U) (hc : ContinuousOn ρ U)
    (hp : ∀ x ∈ U, 0 < ρ x)
    (hν : ν.restrict U = (volume.restrict U).withDensity (fun y => ENNReal.ofReal (ρ y)))
    {x : Space d} (hx : x ∈ U) (K : ℝ → Space d → ℝ) (C B : ℝ)
    (hC : 0 < C) (hB : 0 < B)
    (hK : ∀ᶠ r in 𝓝[>] 0, Continuous (K r) ∧ (∀ y, |K r y| ≤ B * (r^d)⁻¹) ∧
      ∀ y, C*r ≤ ‖y-x‖ → K r y = 0) :
    ∃ M : ℝ, ∀ᶠ r in 𝓝[>] 0, |∫ y, K r y ∂ν| ≤ M := by
  let A := ρ x + 1
  have hA : 0 ≤ A := (hp _ hx).le.trans (le_add_of_nonneg_right zero_le_one)
  have hle := restrict_core_le hU hc hν A
  let _ := locallyFinite_of_le hle
  have hx' : x ∈ core U ρ A := ⟨hx, hp _ hx, lt_add_one _⟩
  refine ⟨B * A * C^d * unitVolume d, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hK, eventually_subset (isOpen_core hU hc A) hx' hC]
    with r hr hk hi
  rw [← Narrow.mass_eq hk.2.2 hi, ← Narrow.mass_eq hk.2.2 (Subset.rfl), ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top ?_).trans
    (scale_bound hle hA x hC hr hB)
  exact fun y _ => (Real.norm_eq_abs _).trans_le (hk.2.1 y)

/-- Positive density and a lower bound on the inner ball prevent the
normalization factor from approaching zero. -/
theorem kernel_mass_eventually_ge (hU : IsOpen U) (hc : ContinuousOn ρ U)
    (hp : ∀ x ∈ U, 0 < ρ x)
    (hν : ν.restrict U = (volume.restrict U).withDensity (fun y => ENNReal.ofReal (ρ y)))
    {x : Space d} (hx : x ∈ U) (K : ℝ → Space d → ℝ) (C B c b : ℝ)
    (hC : 0 < C) (_hB : 0 < B) (hc' : 0 < c) (hb : 0 < b)
    (hK : ∀ᶠ r in 𝓝[>] 0, Continuous (K r) ∧ (∀ y, |K r y| ≤ B * (r^d)⁻¹) ∧
      (∀ y, C*r ≤ ‖y-x‖ → K r y = 0) ∧ (∀ y, 0 ≤ K r y) ∧
      ∀ y, ‖y-x‖ ≤ c*r → b * (r^d)⁻¹ ≤ K r y) :
    ∃ ε > 0, ∀ᶠ r in 𝓝[>] 0, ε ≤ ∫ y, K r y ∂ν := by
  let A := ρ x + 1
  let m := ρ x / 2
  have hm : 0 < m := half_pos (hp _ hx)
  have hx' : x ∈ core U ρ A := ⟨hx, hp _ hx, lt_add_one _⟩
  have hCore := isOpen_core hU hc A
  have hsmall : x ∈ U ∩ ρ ⁻¹' Ioi m := ⟨hx, half_lt_self (hp _ hx)⟩
  let v := ν.restrict (core U ρ A)
  let _ : IsLocallyFiniteMeasure v := locallyFinite_of_le (restrict_core_le hU hc hν A)
  have hν' : v.restrict (core U ρ A) =
      (volume.restrict (core U ρ A)).withDensity (fun y => ENNReal.ofReal (ρ y)) := by
    rw [show v = ν.restrict (core U ρ A) by rfl, Measure.restrict_restrict_of_subset (Subset.rfl)]
    exact restrict_density hν hCore.measurableSet inter_subset_left
  refine ⟨b * m * c^d * unitVolume d, mul_pos (by positivity) (unitVolume_pos d), ?_⟩
  filter_upwards [self_mem_nhdsWithin, hK, eventually_subset hCore hx' hC,
    eventually_subset hCore hx' hc',
    eventually_subset (hc.isOpen_inter_preimage hU isOpen_Ioi) hsmall hc']
    with r hr hk hi hi' hlo
  change 0 < r at hr
  obtain ⟨hcont,_,hs,hpos,hbound⟩ := hk
  rw [← Narrow.mass_eq hs hi, ← scale_volume x hc' hr m b]
  have hInt : Integrable (K r) v := hcont.integrable_of_hasCompactSupport (Narrow.compact hs)
  calc
    _ ≤ b * (r^d)⁻¹ * v.real (closedBall x (c*r)) := by
      exact mul_le_mul_of_nonneg_left
        (density_lower hν' measurableSet_closedBall hi' measure_closedBall_lt_top.ne hm.le
          (fun _ hy => (hlo hy).2.le)) (by positivity)
    _ ≤ ∫ y in closedBall x (c*r), K r y ∂v := by
      exact setIntegral_ge_of_const_le_real measurableSet_closedBall measure_closedBall_lt_top.ne
        (fun y hy => hbound y (by simpa only [mem_closedBall, dist_eq_norm] using hy))
        hInt.integrableOn
    _ ≤ _ := setIntegral_le_integral hInt (Eventually.of_forall hpos)

/-- Normalization uses the actual local mass. Its convergence is not required. -/
theorem ae_normalized_kernel_tendsto (hU : IsOpen U) (hc : ContinuousOn ρ U)
    (hp : ∀ x ∈ U, 0 < ρ x)
    (hν : ν.restrict U = (volume.restrict U).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (u : Lp ℝ 2 ν) :
    ∀ᵐ x ∂ν, x ∈ U → ∀ (K : ℝ → Space d → ℝ) (C B c b : ℝ),
      0 < C → 0 < B → 0 < c → 0 < b →
      (∀ᶠ r in 𝓝[>] 0, Continuous (K r) ∧ (∀ y, |K r y| ≤ B * (r^d)⁻¹) ∧
        (∀ y, C*r ≤ ‖y-x‖ → K r y = 0) ∧ (∀ y, 0 ≤ K r y) ∧
        ∀ y, ‖y-x‖ ≤ c*r → b * (r^d)⁻¹ ≤ K r y) →
      Tendsto (fun r => (∫ y, K r y * u y ∂ν) / (∫ y, K r y ∂ν)) (𝓝[>] 0) (𝓝 (u x)) := by
  filter_upwards [ae_kernel_error_tendsto hU hc hp hν u] with x hx hxU K C B c b hC hB hc' hb hK
  obtain ⟨ε,hε,hpos⟩ := kernel_mass_eventually_ge hU hc hp hν hxU K C B c b hC hB hc' hb hK
  have he := hx hxU K C B hC hB (hK.mono fun _ hk => ⟨hk.1,hk.2.1,hk.2.2.1⟩)
  have hl := he.norm.div_const ε
  rw [norm_zero, zero_div] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [hpos] with r hr
  have hm := hε.trans_le hr
  change ‖(∫ y, K r y * u y ∂ν) / (∫ y, K r y ∂ν) - u x‖ ≤ _
  rw [div_sub' hm.ne', norm_div, Real.norm_of_nonneg hm.le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hε hr

end Kirchhoff.Weights.Domains.Chart
