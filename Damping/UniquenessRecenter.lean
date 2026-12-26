module

public import Damping.UniquenessPad
public import Damping.UniquenessNarrow

@[expose] public section

/-!
# Centring and the spectral sign of the dissipation

Each actual packet may be decomposed into its value at the marked
parameter and its deviation. This does not change the spectral moments
or the differential equation. The dissipative sign is needed only on
the graph of the physical parameter, even if the ball meets the lower
half-plane.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Weights Kirchhoff.Weights.Cluster Damping.SpectralTail
open scoped Topology

variable {ι Y H α : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r d : ι → ℝ}
  {β : ℝ} (F : Narrow ι U ω γ c r) (hβ : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))

abbrev parameter (β : ℝ) (γ : ℝ → ℝ) (d : ι → ℝ) (i : ι) := spectralParam β γ (d i)

abbrev origin (β : ℝ) (γ : ℝ → ℝ) (d r : ι → ℝ) (i : ι) : Balls β γ d r i :=
  centre (parameter β γ d) r i

abbrev mark (g : Curves (Balls β γ d r)) : ι → Pair :=
  central (σ := parameter β γ d) (r := r) g

abbrev deviation (g : Curves (Balls β γ d r)) : Curves (Balls β γ d r) :=
  oscillation (σ := parameter β γ d) (r := r) g

theorem mark_add (g : Curves (Balls β γ d r)) (i : ι) (q : Balls β γ d r i) :
    mark g i + deviation g i q = g i q := by
  change g i (origin β γ d r i) + (g i q - g i (origin β γ d r i)) = _
  abel

theorem mark_bound (g : Curves (Balls β γ d r)) (i : ι) :
    ‖mark g i‖ + ‖deviation g i‖ ≤ 3 * ‖g i‖ := by
  have h := (g i).norm_coe_le_norm (origin β γ d r i)
  change ‖mark g i‖ ≤ ‖g i‖ at h
  have hc := (ContinuousMap.norm_le (ContinuousMap.const (Balls β γ d r i) (mark g i))
    (norm_nonneg (g i))).mpr (fun _ => h)
  exact (add_le_add h ((norm_sub_le _ _).trans
    (add_le_add (le_refl ‖g i‖) hc))).trans_eq (by ring)

theorem strain_mark (g : Curves (Balls β γ d r)) :
    F.strainSum hβ hd (mark g) (deviation g) = F.strainSum hβ hd 0 g := by
  refine tsum_congr (fun i => ?_)
  rw [moment_integral, moment_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    change ((mark g i).1 + (deviation g i q).1)^2 = (0 + (g i q).1)^2
    rw [zero_add, ← Prod.fst_add, mark_add]

theorem kinetic_mark (g : Curves (Balls β γ d r)) :
    F.kineticSum hβ hd (mark g) (deviation g) = F.kineticSum hβ hd 0 g := by
  refine tsum_congr (fun i => ?_)
  rw [moment_integral, moment_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    change ((mark g i).2 + (deviation g i q).2)^2 = (0 + (g i q).2)^2
    rw [zero_add, ← Prod.snd_add, mark_add]

theorem energy_pad (K : Finset ι) (g : partialCurves β γ d r K) :
    F.momentEnergy hβ hd (mark (pad K g)) (deviation (pad K g)) =
      energy (F.truncatedLaw hβ hd K) β 0 g := by
  rw [momentEnergy, F.strain_mark, F.kinetic_mark, F.strain_pad, F.kinetic_pad, energy]

theorem motion_mark {J : Set ℝ} {g : ℝ → Curves (Balls β γ d r)}
    (hg : F.Motion hβ hd J 0 g) :
    F.Motion hβ hd J (fun s => mark (g s)) (fun s => deviation (g s)) := by
  intro i x t ht
  simpa only [Pi.zero_apply, zero_add, mark_add, F.strain_mark] using hg i x t ht

theorem damping_ae (i : ι) :
    ∀ᵐ q ∂F.windows.law (F.curve hβ hd) i, 0 ≤ q.val.2 := by
  apply (ae_map_iff (F.curve hβ hd i).continuous.measurable.aemeasurable
    (measurableSet_le measurable_const continuous_subtypeVal.snd.measurable)).mpr
  apply Eventually.of_forall
  intro x
  have hx := (zero_le_one.trans (F.windows.positive i)).trans x.property.1
  exact mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg β)) (F.regular.2.1 x.val hx)

theorem dissipative_truncated (K : Finset ι) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    dissipative (F.truncatedLaw hβ hd K) (phase (centres β γ d K) (fun i => r i.val) ρ) :=
  phase_dissipative _ hρ fun i => F.damping_ae hβ hd i.val

end Damping.Clusters.Narrow
