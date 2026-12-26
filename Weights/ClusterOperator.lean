module

public import Weights.ClusterTransition

@[expose] public section

/-!
# Dependence of the marked transfer on the normalized kernel

The rescaled oscillator transfer is exactly the physical evolution of
the marked parameter. Its dependence on a finite-dimensional path
therefore follows from the same coefficient estimate as the history.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Real Filter Finset MeasureTheory
open scoped Topology
open Kirchhoff.Cascade.Directions (asPair ofPairOp Op)
open Damping.Arcs (Rop Oop)

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K L : Kernel E}

theorem step_sub (hK : Regular K) (hL : Regular L) (ω : Param) (i : ℕ) :
    ‖step hK ω i - step hL ω i‖ ≤ ‖ω‖ * arcNorm (slice hK i - slice hL i) *
      exp (‖ω‖ * (arcNorm (slice hK i) + arcNorm (slice hL i))) ^ 2 := by
  let p := arcNorm (slice hK i) + arcNorm (slice hL i)
  let d := arcNorm (slice hK i - slice hL i)
  have h : Regular (fun _ => K i) := fun _ => hK i
  have k : Regular (fun _ => L i) := fun _ => hL i
  have ha : Controls 1 (fun _ => K i) (fun _ => p) := fun _ _ t ht =>
    (arcNorm_bound (slice hK i) ⟨t,Ico_subset_Icc_self ht⟩).trans
      (le_add_of_nonneg_right (arcNorm_nonneg _))
  have hb : Controls 1 (fun _ => L i) (fun _ => p) := fun _ _ t ht =>
    (arcNorm_bound (slice hL i) ⟨t,Ico_subset_Icc_self ht⟩).trans
      (le_add_of_nonneg_left (arcNorm_nonneg _))
  have hd : Controls 1 ((fun _ => K i) - (fun _ => L i) : Kernel E) (fun _ => d) :=
    fun _ _ t ht => arcNorm_bound (slice hK i - slice hL i) ⟨t,Ico_subset_Icc_self ht⟩
  have hh := transfer_coefficient h k ha hb hd (ω := ω) le_rfl
  rw [cost,cost,sum_range_one,sum_range_one] at hh
  exact hh

theorem continuous_step_of_slice {X : Type*} [TopologicalSpace X] {A : X → Kernel E}
    (hA : ∀ x, Regular (A x)) {i : ℕ} (hs : Continuous (fun x => slice (hA x) i))
    (ω : Param) : Continuous (fun x => step (hA x) ω i) := by
  rw [continuous_iff_continuousAt]
  intro x
  let b := fun y => ‖ω‖ * arcNorm (slice (hA y) i - slice (hA x) i) *
    exp (‖ω‖ * (arcNorm (slice (hA y) i) + arcNorm (slice (hA x) i))) ^ 2
  have hc := arcNorm_continuous (E := E)
  have hb : Continuous b := by
    unfold b
    exact (continuous_const.mul (hc.comp (hs.sub continuous_const))).mul
      (((continuous_const.mul ((hc.comp hs).add continuous_const)).rexp).pow 2)
  have h0 : b x = 0 := by simp [b,arcNorm_zero]
  have ht : Tendsto b (𝓝 x) (𝓝 0) := h0 ▸ hb.tendsto x
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun y => step_sub (hA y) (hA x) ω i) ht)

end Transfer

namespace Candidate

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β T : ℝ} {ρ : ℕ → ℝ}
  (hβ : 0 ≤ β) (hp : ∀ i, dissipative ν (phase σ r (ρ i))) (hT : 0 ≤ T)
  (low : ℕ → ι) (θ : ℕ → ℝ) (w : Candidate σ r) {N i : ℕ}

theorem step_eq_original (j : ι) (hq : 0 < (σ j).1)
    (hd : 0 < w.duration hβ hp hT low θ i) :
    step (w.regular hβ hp hT low θ) (σ j) i =
    Oop (dampingRatio (σ j)) (w.extended hβ hp hT low θ i)
      ((σ j).1 * ρ i) (w.duration hβ hp hT low θ i) := by
  apply ContinuousLinearMap.ext
  intro z
  let Y := fun s => Oop (dampingRatio (σ j)) (w.extended hβ hp hT low θ i) ((σ j).1 * ρ i) s z
  have hc := w.extended_continuous hβ hp hT low θ i
  have hr := Oop.solves (ρ := (σ j).1 * ρ i) (k := dampingRatio (σ j)) hc rfl
    (w.duration hβ hp hT low θ i) z
  have h0 : Y 0 = z := by simp [Y,Oop.zero hc]
  have hY : ContinuousOn Y (Icc 0 (w.duration hβ hp hT low θ i)) := fun u hu =>
    ((hr u hu).1.prodMk (hr u hu).2).continuousWithinAt
  have he : step (w.regular hβ hp hT low θ) (σ j) i (Y 0) =
      Y (w.duration hβ hp hT low θ i) := by
    refine step_eq_endpoint (w.regular hβ hp hT low θ) hd hY ?_
    intro u hu
    have hu' := Ico_subset_Icc_self hu
    have hm := (hr u hu').1.prodMk (hr u hu').2
    rw [extended,Damping.Arcs.extend_eq _ (Icc_subset_Icc_right
      (w.duration_mem hβ hp hT low θ i).2 hu'),ratio_eq hq] at hm
    exact hm.mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc_left hu.1))
  rw [h0] at he
  exact he

theorem reduced_eq_step (j : ι) (hq : 0 < (σ j).1) (hi : i < N)
    (hd : 0 < w.duration hβ hp hT low θ i) :
    w.reduced hβ hp hT low θ N j i =
      ofPairOp (exp (w.exponent hβ hp hT low θ j i) •
        step (w.regular hβ hp hT low θ) (σ j) i) := by
  rw [reduced,ite_eq_left hi,w.step_eq_original hβ hp hT low θ j hq hd,Oop,
    exponent,neg_mul,smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul]

end Candidate
end Kirchhoff.Weights.Cluster
