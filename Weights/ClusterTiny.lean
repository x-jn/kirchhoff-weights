module

public import Weights.ClusterCompare
public import Weights.ClusterClock
public import Kirchhoff.Cascade.Bands

@[expose] public section

/-!
# Uniform change of the prescribed energy on a packet tube

This bound is computed from the zero-correction data. It applies to
every admissible discrepancy before history is reconstructed. The sum
over the finite support has a majorant independent of its length.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Filter Finset
open scoped Topology
open Damping.Arcs (boost)

variable {ι : Type*} [Fintype ι]
  {Ω : ι → Type*} [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ν j)]
  {f p : Curves Ω} {β H T : ℝ} {L κ : ι → ℝ} {z : ι → Pair}

def energyFactor (β H : ℝ) := (1 + |β| + chartMoment H) * (chartMoment H + 2)

theorem energyFactor_nonneg (β H : ℝ) : 0 ≤ energyFactor β H := by
  unfold energyFactor chartMoment
  positivity

theorem Profile.tube_energy (b : Profile ν β H T (excess L) p)
    (he : energy ν β z 0 ≤ H) (hL : ∀ j, 1 ≤ L j) (hf : ∀ j, ‖f j‖ ≤ κ j)
    (hs : boost H T * (Damping.Arcs.ceiling H * (4 * initialBudget L κ z)) ≤ 1) :
    |energy ν β z f - energy ν β z 0| ≤ energyFactor β H * ∑ j, κ j := by
  have hκ : ∀ j, 0 ≤ κ j := fun j => (norm_nonneg _).trans (hf j)
  have h0 : ∀ j, ‖(0 : Curves Ω) j‖ ≤ κ j := by simpa using hκ
  have hx := initialBudget_le_one b.one b.time hL hs
  have hm := b.initial_pair he he h0 h0 hL hx hx
  have hM : 0 ≤ chartMoment H := by unfold chartMoment; positivity
  refine (energy_change_bound ν β z z hf h0 hL hM hm).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (energyFactor_nonneg β H)
  simp only [pathGap,sub_self,norm_zero,mul_zero,sum_const_zero,Pi.zero_apply,
    sub_zero,zero_add]
  exact sum_le_sum fun j _ => hf j

open Kirchhoff.Cascade

def tubeSum (a R : ℝ) := 2 * (R⁻¹ * (1-a⁻¹)⁻¹)

theorem weighted_tube_sum {a R : ℝ} (hR : 14 ≤ R) (ha : 1 < a) (I : Finset Label)
    (u : I → ℝ) (hu : ∀ j, u j ≤ (Damping.Waits.freq R a j.val.1)^2) :
    (∑ j : I, u j * tolerance (Damping.Waits.freq R a j.val.1)) ≤ tubeSum a R := by
  have h₀ : 0 < R := by linarith
  calc
    _ ≤ ∑ j : I, (scale R a j.val.1)⁻¹ := by
      refine sum_le_sum ?_
      intro j _
      exact tolerance_scale (hR.trans (scale_ge h₀.le ha j.val.1)) (hu j)
    _ ≤ _ := by
      rw [sum_coe_sort I (fun i => (scale R a i.1)⁻¹)]
      simpa [tubeSum] using sum_varrho_labels h₀ ha I

theorem tube_sum {a R : ℝ} (hR : 14 ≤ R) (ha : 1 < a) (I : Finset Label) :
    (∑ j : I, tolerance (Damping.Waits.freq R a j.val.1)) ≤ tubeSum a R := by
  have hu (j : I) : 1 ≤ (Damping.Waits.freq R a j.val.1)^2 := by
    have h := hR.trans (scale_ge (by linarith : 0 ≤ R) ha j.val.1)
    change 1 ≤ (scale R a j.val.1)^2
    nlinarith only [h]
  simpa only [one_mul] using weighted_tube_sum hR ha I (fun _ => 1) hu

theorem tubeSum_tendsto (a : ℝ) : Tendsto (tubeSum a) atTop (𝓝 0) := by
  unfold tubeSum
  simpa only [zero_mul,mul_zero] using
    (((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (1-a⁻¹)⁻¹).const_mul 2)

theorem eventual_tube_energy {a δ : ℝ} (ha : 1 < a) (hδ : 0 < δ) (β H : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ I : Finset Label,
      energyFactor β H * (∑ j : I, tolerance (Damping.Waits.freq R a j.val.1)) ≤ δ := by
  have h : Tendsto (fun R => energyFactor β H * tubeSum a R) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tubeSum_tendsto a).const_mul (energyFactor β H)
  filter_upwards [eventually_ge_atTop 14,h.eventually_le_const hδ] with R hR he
  exact fun I => (mul_le_mul_of_nonneg_left (tube_sum hR ha I) (energyFactor_nonneg β H)).trans he

end Kirchhoff.Weights.Cluster
