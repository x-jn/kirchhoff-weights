module

public import Weights.ClusterForecast

@[expose] public section

/-!
# Continuity of the periodic history in time and frequency

Joint continuity is needed before averaging a velocity over its
spectral window. The estimate uses the entire two-dimensional ball.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Finset Real Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem continuous_moving_transfer {X : Type*} [TopologicalSpace X] {A : X → Kernel E}
    (hA : ∀ x, Regular (A x)) (n : ℕ)
    (hcont : ∀ i < n, Continuous (fun x => slice (hA x) i))
    {ω : X → Param} (hω : Continuous ω) :
    Continuous (fun x => transfer (hA x) (ω x) n) := by
  rw [continuous_iff_continuousAt]
  intro x
  let a := fun y => cost n (fun i => arcNorm (slice (hA y) i) + arcNorm (slice (hA x) i))
  let d := fun y => cost n (fun i => arcNorm (slice (hA y) i - slice (hA x) i))
  have hcn := arcNorm_continuous (E := E)
  have ha : Continuous a := by
    unfold a cost
    apply continuous_finsetSum
    intro i hi
    have hc := hcont i (mem_range.mp hi)
    have hc' : Continuous (fun _ : X => arcNorm (slice (hA x) i)) := continuous_const
    exact (hcn.comp hc).add hc'
  have hd : Continuous d := by
    unfold d cost
    apply continuous_finsetSum
    intro i hi
    have hc := hcont i (mem_range.mp hi)
    have hc' : Continuous (fun _ : X => slice (hA x) i) := continuous_const
    exact hcn.comp (hc.sub hc')
  let b := fun y => ‖ω y‖ * d y * exp (‖ω y‖ * a y) ^ 2 +
    ‖transfer (hA x) (ω y) n - transfer (hA x) (ω x) n‖
  have hb : Continuous b :=
    ((hω.norm.mul hd).mul (((hω.norm.mul ha).rexp).pow 2)).add
      ((((continuous_transfer (hA x) n).comp hω).sub continuous_const).norm)
  have hdx : d x = 0 := by
    apply sum_eq_zero
    intro i _
    rw [sub_self]
    exact arcNorm_zero (E := E)
  have hbx : b x = 0 := by simp [b, hdx]
  have hlim : Tendsto b (𝓝 x) (𝓝 0) := hbx ▸ hb.tendsto x
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hlim)
  have ht := dist_triangle (transfer (hA y) (ω y) n) (transfer (hA x) (ω y) n)
    (transfer (hA x) (ω x) n)
  simp only [dist_eq_norm] at ht
  refine ht.trans (add_le_add ?_ le_rfl)
  let u := fun i => arcNorm (slice (hA y) i) + arcNorm (slice (hA x) i)
  have hu : Controls n (A y) u := fun i hi t ht =>
    (slice_bound (hA y) n i hi t ht).trans (le_add_of_nonneg_right (arcNorm_nonneg _))
  have hv : Controls n (A x) u := fun i hi t ht =>
    (slice_bound (hA x) n i hi t ht).trans (le_add_of_nonneg_left (arcNorm_nonneg _))
  exact transfer_coefficient (hA y) (hA x) hu hv (slice_sub_bound _ _ _) le_rfl

end Kirchhoff.Weights.Cluster

namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster MeasureTheory

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}

theorem trace_continuous (b : Scale σ r) (p : Orbit ι) (s : State σ r) (i : ι) :
    Continuous (fun y : ℝ × Band (σ i) (r i) => trace b p s i y.1 y.2) := by
  let X := ℝ × Band (σ i) (r i)
  have hs : ∀ j < 1, Continuous (fun y : X => slice (kernel_regular b p y.1) j) := by
    intro j _
    apply ContinuousMap.continuous_of_continuous_uncurry
    have ht : Continuous (fun y : X × ↥(Set.Icc (0:ℝ) 1) => y.1.1) :=
      continuous_fst.comp continuous_fst
    have hu := (profile_continuous p).comp (ht.mul (continuous_subtypeVal.comp continuous_snd))
    exact continuous_generator.comp ((ht.prodMk (ht.mul hu)).const_smul b.ρ)
  exact (continuous_moving_transfer (fun y : X => kernel_regular b p y.1) 1 hs
    (continuous_subtypeVal.comp continuous_snd)).clm_apply ((s.z i).continuous.comp continuous_snd)

theorem continuous_trace (b : Scale σ r) (p : Orbit ι) (s : State σ r) (i : ι) :
    Continuous (trace b p s i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact trace_continuous ..

end Kirchhoff.Unified.Forecast.Packet
