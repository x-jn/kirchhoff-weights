module

public import Weights.ClusterForecastInitial
public import Weights.ClusterExternal

@[expose] public section

/-!
# Reading the two model moments on a finite support

The active coordinates can be filled arbitrarily in the outgoing
reading. Subtracting their central squares gives exactly the two
integrals of the retained packets.
-/

noncomputable section

namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster MeasureTheory Finset
open scoped Classical

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
    {b : Scale σ r} {s : State σ r} {I : Finset ι} {A : Finset I}

def fill (b : Scale σ r) (s : State σ r) (A : Finset I) (z : I → Pair) (j : I) : Pair :=
  if j ∈ A then z j else retainedPoint b s j.val

def residual (b : Scale σ r) (s : State σ r) (I : Finset ι) : Slice σ r I :=
  fun j => retainedError b s j.val

theorem fill_eq (hI : b.old ⊆ I) (hA : ∀ j ∈ A, j.val ∉ b.old)
    (s : State σ r) (z : I → Pair) (f : Pair → ℝ) (hf : f 0 = 0) :
    (∑ j : I, ∫ q, f (fill b s A z j + residual b s I j q) ^ 2 ∂b.ν j.val) -
      (∑ j ∈ A, f (fill b s A z j) ^ 2) = component b f s.z := by
  let c := fun i => ∫ q, f (s.z i q) ^ 2 ∂b.ν i
  have hm : (∑ j : I, if j.val ∈ b.old then c j.val else 0) = component b f s.z := by
    have he : I.filter (fun j => j ∈ b.old) = b.old := by
      ext j
      rw [mem_filter]
      exact and_iff_right_of_imp fun hj => hI hj
    rw [sum_coe_sort I (fun j => if j ∈ b.old then c j else 0),← sum_filter,he]
    rfl
  have ha : (∑ j ∈ A, f (fill b s A z j) ^ 2) =
      ∑ j : I, if j ∈ A then f (fill b s A z j) ^ 2 else 0 := by
    rw [← sum_filter]
    congr 1
    ext j
    simp
  rw [← hm,ha,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ A
  · have hk := hA j hj
    simp only [ite_eq_left hj,ite_eq_right hk,residual,retainedError]
    simp
  by_cases hk : j.val ∈ b.old
  · simp only [ite_eq_right hj,ite_eq_left hk,sub_zero,fill,retainedPoint,residual,retainedError]
    have hz (q : Band (σ j.val) (r j.val)) :
        central s.z j.val + oscillation s.z j.val q = s.z j.val q := by
      change central s.z j.val + (s.z j.val q - central s.z j.val) = _
      abel
    simp only [hz,c]
  simp [hj,hk,fill,retainedPoint,residual,retainedError,hf]

theorem external_fill (hI : b.old ⊆ I) (hA : ∀ j ∈ A, j.val ∉ b.old)
    (s : State σ r) (z : I → Pair) :
    externalX (fun j : I => b.ν j.val) A (fill b s A z) (residual b s I) =
      component b Prod.fst s.z ∧
    externalV (fun j : I => b.ν j.val) A (fill b s A z) (residual b s I) =
      component b Prod.snd s.z := by
  rw [externalX,externalV,strain_integral,kinetic_integral]
  exact ⟨fill_eq hI hA s z Prod.fst rfl,fill_eq hI hA s z Prod.snd rfl⟩

end Kirchhoff.Unified.Forecast.Packet
