module

public import Damping.Energy
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Balance with the specified data and total loss over a lifespan

Taking the limit of the scalar energy identity at a terminal time requires
no limiting displacement or velocity. In particular, conservation of the
scalar energy at zero damping is compatible with loss of a strong trace.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping.Energy

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u v : ℝ → Y → E} {u₀ v₀ : Y → E} {J : Set ℝ} {a t G μ : ℝ}

/-- The solution concept includes the true initial graph domain, even
though the initial modal values are prescribed only almost everywhere. -/
theorem initial_domain (h : Local.IsSolution ν ω g m J a u₀ v₀ u v) :
    Local.InDomain ν ω u₀ v₀ := by
  have hu : u a =ᵐ[ν] u₀ := h.modes.mono fun _ hy => hy.initialU
  have hv : v a =ᵐ[ν] v₀ := h.modes.mono fun _ hy => hy.initialV
  have hd := h.domain a h.start
  refine ⟨hd.measU.congr hu, hd.measV.congr hv, hd.disp.congr ?_, hd.weighted.congr ?_⟩
  · exact hu.mono fun _ hy => congrArg (fun x : E => ‖x‖ ^ 2) hy
  · filter_upwards [hu, hv] with y hy hz
    exact congrArg₂ (Local.density (ω y)) hy hz

/-- The energy of the prescribed data is independent of the choice of
representatives at the initial time. -/
theorem total_initial (h : Local.IsSolution ν ω g m J a u₀ v₀ u v) :
    total ν ω m (u a) (v a) = total ν ω m u₀ v₀ := by
  have hx : Local.strain ν ω (u a) = Local.strain ν ω u₀ := by
    apply integral_congr_ae
    filter_upwards [h.modes] with y hy
    exact congrArg (fun x : E => ‖ω y • x‖ ^ 2) hy.initialU
  have hv : (∫ y, ‖v a y‖ ^ 2 ∂ν) = ∫ y, ‖v₀ y‖ ^ 2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [h.modes] with y hy
    exact congrArg (fun x : E => ‖x‖ ^ 2) hy.initialV
  unfold total
  rw [hx, hv]

/-- Conservation for every time of the undamped spectral solution. Both
directions of the interval are allowed. -/
theorem conserved (h : Local.IsSolution ν ω (fun _ => 0) m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hm : ContinuousOn m (Ici 0)) (ht : t ∈ J) :
    total ν ω m (u t) (v t) = total ν ω m u₀ v₀ := by
  have hb {s r : ℝ} := balance (s := s) (t := r) h hJ hω hmω (fun _ => le_rfl) measurable_const
    (G := 0) le_rfl (fun _ => by simp) hm
  rw [← total_initial h]
  rcases le_total a t with hat | hta
  · simpa using hb h.start ht hat
  · simpa using (hb ht h.start hta).symm

/-- The affine law used in the energy relay has the same primitive
before and after passing to the spectral representation. -/
theorem potential_affine (β S : ℝ) :
    potential (fun r => β + r) S = β * S + S ^ 2 / 2 := by
  unfold potential
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (show IntervalIntegrable (fun r : ℝ => r) volume 0 S from
      continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
  simp [smul_eq_mul, mul_comm]

theorem affine_conserved {β : ℝ}
    (h : Local.IsSolution ν ω (fun _ => 0) (fun r => β + r) J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) (ht : t ∈ J) :
    (∫ y, ‖v t y‖ ^ 2 ∂ν) +
      (β * Local.strain ν ω (u t) + Local.strain ν ω (u t) ^ 2 / 2) =
    (∫ y, ‖v₀ y‖ ^ 2 ∂ν) +
      (β * Local.strain ν ω u₀ + Local.strain ν ω u₀ ^ 2 / 2) := by
  simpa only [total, potential_affine] using
    conserved h hJ hω hmω (continuous_const.add continuous_id).continuousOn ht

variable (h : Local.IsSolution ν ω g m J a u₀ v₀ u v) (hJ : J.OrdConnected)
  (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
  (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
  (hm : ContinuousOn m (Ici 0)) (hμ : 0 < μ) (hμm : ∀ S ≥ 0, μ ≤ m S)

include h hJ hω hmω hg hmg hG hgG hm hμ hμm

/-- Explicit bound for the displacement and velocity dissipation on the
whole forward lifespan. Its right side is independent of the lifespan. -/
theorem lifetime_dissipation :
    let A := total ν ω m u₀ v₀
    let D := fun r => dissipation ν ω g (m (Local.strain ν ω (u r))) (u r) (v r)
    IntegrableOn D (J ∩ Ici a) ∧
      (∫ r in J ∩ Ici a, D r) ≤ (3 + 4 * (2 * G) ^ 2 / μ) * (A / 4) +
        4 * (2 * G * (A + A / μ)) := by
  refine integral_forward_le hJ h.start ?_ ?_
  · intro r
    exact dissipation_nonneg hg (hμ.le.trans (hμm _ (strain_nonneg ν ω (u r)))) ν ω _ _
  · intro r hr har
    exact integral_dissipation_le h hJ hω hmω hg hmg hG hgG hm hμ hμm
      h.start hr har (total_initial h).le

/-- The velocity loss accounts for all change in the scalar energy at
the end of an arbitrary interval, finite or infinite. -/
theorem lifetime_balance :
    let P := fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν
    IntegrableOn P (J ∩ Ici a) ∧
    4 * (∫ r in J ∩ Ici a, P r) ≤ total ν ω m u₀ v₀ ∧
    Tendsto (fun t : ↥(J ∩ Ici a) => total ν ω m (u t) (v t)) atTop
      (𝓝 (total ν ω m u₀ v₀ - 4 * (∫ r in J ∩ Ici a, P r))) := by
  have : Nonempty ↥(J ∩ Ici a) := ⟨⟨a, h.start, mem_Ici.mpr le_rfl⟩⟩
  let P := fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν
  have hi : IntegrableOn P (J ∩ Ici a) :=
    integrableOn_velocity_loss h hJ hω hmω hg hmg hG hgG hm hμ hμm
  have hl : Tendsto (fun t : ↥(J ∩ Ici a) => total ν ω m (u t) (v t)) atTop
      (𝓝 (total ν ω m u₀ v₀ - 4 * (∫ r in J ∩ Ici a, P r))) := by
    refine (tendsto_const_nhds.sub ((tendsto_integral_forward hJ h.start hi).const_mul 4)).congr' ?_
    refine Eventually.of_forall fun t => ?_
    have hb := balance h hJ hω hmω hg hmg hG hgG hm h.start t.2.1 t.2.2
    rw [total_initial h] at hb
    exact sub_eq_of_eq_add hb.symm
  exact ⟨hi, sub_nonneg.mp (ge_of_tendsto hl (Eventually.of_forall fun t =>
    total_nonneg hm hμ.le hμm ν ω (u t) (v t))), hl⟩


omit h hJ in
/-- For a positive-length half-open interval the preceding conclusion is
a full left limit in physical time, with the actual loss integral. -/
theorem tendsto_total_left {T : ℝ}
    (hs : Local.IsSolution ν ω g m (Ico a T) a u₀ v₀ u v) :
    let P := fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν
    IntegrableOn P (Ico a T) ∧
    Tendsto (fun t => total ν ω m (u t) (v t)) (𝓝[<] T)
      (𝓝 (total ν ω m u₀ v₀ - 4 * (∫ r in Ico a T, P r))) := by
  let P := fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν
  have hi : IntegrableOn P (Ico a T) := by
    have hl := integrableOn_velocity_loss hs ordConnected_Ico hω hmω hg hmg hG hgG hm hμ hμm
    exact hl.mono_set fun _ ht => ⟨ht, ht.1⟩
  have hI : IntegrableOn P (Icc a T) :=
    (integrableOn_Icc_iff_integrableOn_Ico (by finiteness)).2 hi
  have hle : 𝓝[<] T ≤ 𝓝[Icc a T] T :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hs.start.2) Ioo_subset_Icc_self))
  have hl : Tendsto (fun t => ∫ r in Icc a t, P r) (𝓝[<] T)
      (𝓝 (∫ r in Ico a T, P r)) := by
    rw [← integral_Icc_eq_integral_Ico]
    exact ((intervalIntegral.continuousOn_primitive_Icc hI) T
      (right_mem_Icc.mpr hs.start.2.le)).tendsto.mono_left hle
  refine ⟨hi, (tendsto_const_nhds.sub (hl.const_mul 4)).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hs.start.2] with t ht
  have hb := balance hs ordConnected_Ico hω hmω hg hmg hG hgG hm hs.start
    (show t ∈ Ico a T from ⟨ht.1.le, ht.2⟩) ht.1.le
  rw [total_initial hs] at hb
  change total ν ω m u₀ v₀ - 4 * (∫ r in Icc a t, P r) = total ν ω m (u t) (v t)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1.le]
  exact sub_eq_of_eq_add hb.symm

end Damping.Energy
