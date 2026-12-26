module

public import Weights.ClusterNarrow

@[expose] public section

/-!
# Continuity and causality of reconstruction

The parameter space can be the box of central coordinates with its
subspace topology. No compactness of a space of spectral multipliers is
used. Only the kernels of earlier arcs enter a history at node n.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Finset Real Filter
open scoped Topology

section ArcNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar norm curve of a time-dependent operator family. -/
def arcMagnitude (f : C(↥(Set.Icc (0:ℝ) 1), Family E)) :
    C(↥(Set.Icc (0:ℝ) 1), ℝ) :=
  ⟨fun t => ‖f t‖, (@continuous_norm (Family E) _).comp f.continuous⟩

def arcNorm (f : C(↥(Set.Icc (0:ℝ) 1), Family E)) : ℝ := ‖arcMagnitude f‖

theorem arcNorm_nonneg (f : C(↥(Set.Icc (0:ℝ) 1), Family E)) : 0 ≤ arcNorm f :=
  norm_nonneg (arcMagnitude f)

theorem arcNorm_bound (f : C(↥(Set.Icc (0:ℝ) 1), Family E))
    (t : ↥(Set.Icc (0:ℝ) 1)) : ‖f t‖ ≤ arcNorm f := by
  have h := (arcMagnitude f).norm_coe_le_norm t
  change ‖‖f t‖‖ ≤ arcNorm f at h
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f t))] at h
  exact h

theorem arcNorm_continuous : Continuous (arcNorm (E := E)) := by
  have h : Continuous (arcMagnitude (E := E)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (@continuous_norm (Family E) _).comp continuous_eval
  exact (@continuous_norm C(↥(Set.Icc (0:ℝ) 1), ℝ) _).comp h

theorem arcNorm_zero : arcNorm (E := E) 0 = 0 := by
  have hz : arcMagnitude (E := E) 0 = 0 :=
    ContinuousMap.ext fun _ => @norm_zero (Family E) _
  rw [arcNorm, hz]
  exact @norm_zero C(↥(Set.Icc (0:ℝ) 1), ℝ) _

end ArcNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : Kernel E} {n : ℕ}

/-- Restriction of a kernel to its normalized time interval. -/
def slice (hK : Regular K) (i : ℕ) : C(↥(Set.Icc (0:ℝ) 1), Family E) :=
  ⟨fun t => K i t, (hK i).domRestrict⟩

theorem slice_bound (hK : Regular K) (n : ℕ) :
    Controls n K (fun i => arcNorm (slice hK i)) :=
  fun i _ t ht => arcNorm_bound (slice hK i) ⟨t, Ico_subset_Icc_self ht⟩

theorem slice_sub_bound (hK : Regular K) (hL : Regular L) (n : ℕ) :
    Controls n (K-L) (fun i => arcNorm (slice hK i - slice hL i)) :=
  fun i _ t ht => arcNorm_bound
    (slice hK i - slice hL i) ⟨t, Ico_subset_Icc_self ht⟩

variable [CompleteSpace E]

/-- Equality of prior kernels on the unit intervals suffices, without
any condition on future arcs. -/
theorem node_congr (hK : Regular K) (hL : Regular L)
    (heq : ∀ i < n, ∀ t ∈ Ico (0:ℝ) 1, K i t = L i t) (ω : Param) (z : E) :
    node hK ω z n = node hL ω z n := by
  have hy := history_solves hK ω z n
  have hx : Solves n L ω z (history hK ω z) := {
    toLinked := hy.toLinked
    init := hy.init
    ode := fun i hi t ht => by rw [← heq i hi t ht]; exact hy.ode i hi t ht }
  simpa only [history_zero] using (hx.unique (history_solves hL ω z n) hL).2

theorem deviations_congr (hK : Regular K) (hL : Regular L)
    (heq : ∀ i < n, ∀ t ∈ Ico (0:ℝ) 1, K i t = L i t) (σ : Param) (r : ℝ) (z : E) :
    deviations hK σ r z n = deviations hL σ r z n := by
  apply ContinuousMap.ext
  intro ω
  change deviation hK ω σ z n = deviation hL ω σ z n
  rw [deviation, deviation, node_congr hK hL heq, node_congr hK hL heq]

/-- Comparison in the sup norm, with no smallness assumption on the
kernels. -/
theorem deviations_norm (hK : Regular K) (hL : Regular L) (σ : Param) (r : ℝ) (z w : E) (n : ℕ) :
    let A := cost n (fun i => arcNorm (slice hK i) + arcNorm (slice hL i))
    let D := cost n (fun i => arcNorm (slice hK i - slice hL i))
    ‖deviations hK σ r z n - deviations hL σ r w n‖ ≤
      radius r * (A * ‖z-w‖ + ‖w‖ * D) * exp (5 * ((‖σ‖ + 2) * A)) := by
  let a := fun i => arcNorm (slice hK i) + arcNorm (slice hL i)
  have ha : Controls n K a := fun i hi t ht =>
    (slice_bound hK n i hi t ht).trans (le_add_of_nonneg_right (arcNorm_nonneg (slice hL i)))
  have ha' : Controls n L a := fun i hi t ht =>
    (slice_bound hL n i hi t ht).trans (le_add_of_nonneg_left (arcNorm_nonneg (slice hK i)))
  have hd := slice_sub_bound hK hL n
  have hA := ha.cost_nonneg
  have hD := hd.cost_nonneg
  have hr := radius_pos r
  dsimp only
  refine (ContinuousMap.norm_le _ ?_).mpr ?_
  · exact mul_nonneg (mul_nonneg hr.le
      (add_nonneg (mul_nonneg hA (norm_nonneg _)) (mul_nonneg (norm_nonneg _) hD)))
      (exp_pos _).le
  intro ω
  have hω : ‖(ω:Param)‖ ≤ ‖σ‖ + 2 := by
    have h := norm_le_norm_sub_add (ω:Param) σ
    have hh := (mem_interval_iff.mp ω.property).trans (radius_le_two _)
    linarith
  exact deviation_sub_bound hK hL ha ha' hd hω (le_add_of_nonneg_right zero_le_two)
    (mem_interval_iff.mp ω.property) (w := w) (z := z) le_rfl le_rfl

/-- The finite history depends continuously on a parameter whenever
the earlier normalized arcs and the initial pair do. -/
theorem continuous_history {X : Type*} [TopologicalSpace X] {A : X → Kernel E}
    (hA : ∀ x, Regular (A x)) (n : ℕ)
    (hcont : ∀ i < n, Continuous (fun x => slice (hA x) i))
    {z : X → E} (hz : Continuous z) (σ : Param) (r : ℝ) :
    Continuous (fun x => deviations (hA x) σ r (z x) n) := by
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
  let b := fun y => radius r * (a y * ‖z y-z x‖ + ‖z x‖ * d y) *
    exp (5 * ((‖σ‖ + 2) * a y))
  have hb : Continuous b := by
    unfold b
    exact (continuous_const.mul ((ha.mul (hz.sub continuous_const).norm).add
      (continuous_const.mul hd))).mul ((continuous_const.mul (continuous_const.mul ha)).rexp)
  have hdx : d x = 0 := by
    apply sum_eq_zero
    intro i _
    rw [sub_self]
    exact arcNorm_zero (E := E)
  have hbx : b x = 0 := by simp [b, hdx]
  have hlim : Tendsto b (𝓝 x) (𝓝 0) := hbx ▸ hb.tendsto x
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _)
      (fun y => deviations_norm (hA y) (hA x) σ r (z y) (z x) n) hlim)

end Kirchhoff.Weights.Cluster
