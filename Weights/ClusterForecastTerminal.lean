module

public import Weights.ClusterForecastShift

@[expose] public section

/-!
# The two model readings at the last old middle

The retained packets agree exactly there. Every omitted passive
center is small. The velocities at the marked active labels may
be large but their signed corrections are small.
-/

noncomputable section

namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster MeasureTheory Finset
open scoped Classical

variable {ι : Type*} {σ : ι → Param} {r ε : ι → ℝ}
    {b : Scale σ r} {I : Finset ι} {A : Finset I}
    {z : I → Pair} {h : Slice σ r I} {H W E : ℝ}

theorem initial_match (hI : b.old ⊆ I)
    (hc : ∀ j : I, h j (centre σ r j.val) = 0)
    {j : I} (hj : j.val ∈ b.old) (E : ℝ) (z : I → Pair) :
    retainedPoint b (initial b I (assemble z h) E) j.val = z j ∧
      residual b (initial b I (assemble z h) E) I j = h j := by
  have hp : central (assemble z h) j = z j := by
    rw [central,assemble_apply]
    change z j + h j (centre σ r j.val) = z j
    rw [hc,add_zero]
  refine ⟨(initial_point hI hj _ E).trans hp,?_⟩
  rw [residual,initial_error hI hj]
  apply ContinuousMap.ext
  intro q
  change assemble z h j q - central (assemble z h) j = h j q
  rw [assemble_apply,hp,add_sub_cancel_left]

theorem view_jump (hI : b.old ⊆ I) (hA : ∀ j ∈ A, j.val ∉ b.old)
    (he : ∀ j ∈ I, ε j ∈ Set.Icc (0:ℝ) 1)
    (hh : ∀ j : I, ‖h j‖ ≤ ε j.val ^ 2)
    (hc : ∀ j : I, h j (centre σ r j.val) = 0)
    (hH : 0 ≤ H) (ha : ∀ j ∈ A, ‖z j‖ ≤ H)
    (hp : ∀ j : I, j ∉ A → ‖z j‖ ≤ ε j.val)
    (hs : ∀ j ∈ b.old, ‖(initial b I (assemble z h) E).z j‖ ≤ ε j)
    (hW : 0 ≤ W) (hu : W ≤ 1) (ho : ∀ j ∈ I, j ∉ b.old → ε j ≤ W)
    (hE : energy (fun j : I => b.ν j.val) b.β z h = E)
    (ht : shiftCost b.β H * (∑ j : I, ε j.val) ≤ 1) :
    dist (view b (initial b I (assemble z h) E))
      (parameters (fun j : I => b.ν j.val) A b.β z h) ≤ W := by
  have hh' (j : I) : ‖h j‖ ≤ ε j.val :=
    (hh j).trans (by
      rw [sq]
      exact mul_le_of_le_one_right (he _ j.property).1 (he _ j.property).2)
  refine (view_shift (J := 0) hI hA he hh' hs hH ?_ ?_ hW hu ?_ ?_ ht).trans_eq (by ring)
  · intro j hj
    refine ⟨ha j hj,(hh j).trans ?_⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_left (ho _ j.property (hA j hj)) (he _ j.property).1
  · intro j hj
    refine ⟨hp j hj,?_⟩
    by_cases hj' : j.val ∈ b.old
    · rw [(initial_match hI hc hj' E z).1,sub_self,norm_zero]
      exact hW
    rw [retainedPoint,ite_eq_right hj',sub_zero]
    exact (hp j hj).trans (ho _ j.property hj')
  · intro j
    by_cases hj : j.val ∈ b.old
    · rw [(initial_match hI hc hj E z).2,sub_self,norm_zero]
      exact hW
    rw [residual,retainedError,ite_eq_right hj,sub_zero]
    exact (hh' j).trans (ho _ j.property hj)
  · rw [hE]
    change |E-E| ≤ _
    simp

end Kirchhoff.Unified.Forecast.Packet
