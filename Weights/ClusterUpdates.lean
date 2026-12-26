module

public import Weights.ClusterOperator

@[expose] public section

/-!
# Continuity of all parts of the packet update

The parameter topology is arbitrary. In the application it is the
ordinary topology on the finite box of central coordinates. Values
of the clock at and after the last node are padded by zero.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster.Candidate

open Set MeasureTheory
open Kirchhoff.Cascade.Directions (ofPairOp)

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β T : ℝ} {ρ : ℕ → ℝ}
  (hβ : 0 ≤ β) (hp : ∀ i, dissipative ν (phase σ r (ρ i))) (hT : 0 ≤ T)
  (low : ℕ → ι) (θ : ℕ → ℝ) {N i : ℕ}
  {X : Type*} [TopologicalSpace X] {u : X → Candidate σ r}

theorem reduced_continuous (j : ι) (hq : 0 < (σ j).1) (hi : i < N)
    (ha : Continuous (fun x => (u x).arcs hβ hp hT low θ i))
    (ht : Continuous (fun x => (u x).duration hβ hp hT low θ i))
    (hd : ∀ x, 0 < (u x).duration hβ hp hT low θ i) :
    Continuous (fun x => (u x).reduced hβ hp hT low θ N j i) := by
  have hs : Continuous (fun x => slice ((u x).regular hβ hp hT low θ) i) := by
    simpa only [slice_arcs] using ha
  have hh := continuous_step_of_slice (fun x => (u x).regular hβ hp hT low θ) hs (σ j)
  have he : Continuous (fun x => (u x).exponent hβ hp hT low θ j i) :=
    continuous_const.mul ht
  simp_rw [fun x => (u x).reduced_eq_step hβ hp hT low θ j hq hi (hd x)]
  exact ofPairOp.continuous.comp (he.rexp.smul hh)

theorem zero_duration (w : Candidate σ r) (hc : ∀ g, w.clock i g = 0) :
    w.duration hβ hp hT low θ i = 0 := by
  rw [duration,hc,clip_eq ⟨le_rfl,hT⟩]

theorem updates_continuous (R : ℕ → Set (X × Packets σ r))
    (hbase : ∀ i ≤ N, Continuous (fun x => (u x).base i))
    (hvalue : ∀ i ≤ N, Continuous (fun x => (u x).value i))
    (hclock : ∀ i < N, ContinuousOn (fun p : X × Packets σ r => (u p.1).clock i p.2) (R i))
    (hR : ∀ i < N, ∀ x, (x, (u x).errors hβ hp hT low θ i) ∈ R i)
    (hd : ∀ i < N, ∀ x, 0 < (u x).duration hβ hp hT low θ i)
    (hpad : ∀ i, N ≤ i → ∀ x g, (u x).clock i g = 0)
    (hq : ∀ j, 0 < (σ j).1) :
    (∀ i ≤ N, Continuous (fun x => (u x).arrival hβ hp hT low θ i)) ∧
    (∀ i < N, Continuous (fun x => (u x).spent hβ hp hT low θ i)) ∧
    (∀ j i, Continuous (fun x => (u x).reduced hβ hp hT low θ N j i)) ∧
    (∀ j i, Continuous (fun x => (u x).exponent hβ hp hT low θ j i)) := by
  have h := continuous_arrival_spent hβ hp hT low θ R hbase hvalue hclock hR
  have h₀ := continuous_errors hβ hp hT low θ R hbase hvalue hclock hR
  refine ⟨?_,fun i hi => (h i hi).2.2,?_,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with hi | hi
    · subst i
      simp_rw [arrival,fun x => (u x).zero_duration hβ hp hT low θ (hpad N le_rfl x),
        trajectory_initial]
      have hg := h₀.2 N le_rfl
      have hz := continuous_restored ν (low N) (θ N) β (hvalue N le_rfl) (hbase N le_rfl) hg
      exact assemble_continuous (continuous_pi_iff.mp hz) hg
    exact (h i hi).2.1
  · intro j i
    by_cases hi : i < N
    · exact reduced_continuous hβ hp hT low θ j (hq j) hi (h₀.1 i hi) (h i hi).1 (hd i hi)
    simp only [reduced,ite_eq_right hi]
    exact continuous_const
  intro j i
  by_cases hi : i < N
  · exact continuous_const.mul (h i hi).1
  simp_rw [exponent,fun x => (u x).zero_duration hβ hp hT low θ (hpad i (not_lt.mp hi) x)]
  exact continuous_const

end Kirchhoff.Weights.Cluster.Candidate
