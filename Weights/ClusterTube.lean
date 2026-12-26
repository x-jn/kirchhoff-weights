module

public import Weights.ClusterPath

@[expose] public section

/-!
# Staying inside the prescribed spectral tube

At an unmatched section the quadratic formula may be evaluated at a
negative discriminant. With the real square root extended by zero the
energy remains bounded by the larger of the requested level and the
energy at zero central velocity. This gives chronological control of
the history before a fixed point has been found.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β T H B C : ℝ} {ρ : ℕ → ℝ} {N : ℕ}

theorem restored_energy_le (low : ι) {θ E : ℝ} (z : ι → Pair) (h : Packets σ r)
    (hθ : θ^2 = 1) (he : E ≤ H) (hz : energy ν β (replaceV low z 0) h ≤ H) :
    energy ν β (restored ν low θ β E z h) h ≤ H := by
  rcases le_total 0 (E - energy ν β (replaceV low z 0) h + (meanV ν low h)^2) with hd | hd
  · exact (sectionVelocity_energy ν low z h hθ hd).trans_le he
  rw [restored,energy_replaceV,sectionVelocity,lowRoot,Real.sqrt_eq_zero_of_nonpos hd]
  linarith only [hz,sq_nonneg (meanV ν low h)]

theorem stiffness_le_of_energy (hβ : 0 ≤ β) {z : Packets σ r} (he : energy ν β 0 z ≤ H) :
    |coefficient ν β z| ≤ β + H + 1 := by
  rw [energy_zero] at he
  rw [coefficient,abs_of_nonneg (add_nonneg hβ (strain_nonneg ν 0 z))]
  nlinarith only [he,kinetic_nonneg ν 0 z,mul_nonneg hβ (strain_nonneg ν 0 z),
    sq_nonneg (strain ν 0 z - 1)]

namespace Candidate

variable (hβ : 0 ≤ β) (hp : ∀ i, dissipative ν (phase σ r (ρ i))) (hT : 0 ≤ T)
  (low : ℕ → ι) (θ : ℕ → ℝ) (w : Candidate σ r)

/-- Numerical conditions on the parameters and the initial centre. -/
structure Scale (N : ℕ) (B C : ℝ) : Prop where
  one : 1 ≤ B
  time : T ≤ B
  unit : ∀ i < N, 0 < ρ i
  total : cost N (fun i => 2 * B ^ 2 * ρ i) ≤ 1
  size : 1 ≤ C
  wide : ∀ j, 14 * C ≤ r j
  centre : ∀ j, ‖σ j‖ + 2 ≤ C * r j
  seed : ∀ j, ‖w.seed ν β low θ j‖ ≤ C

def Tube (σ : ι → Param) (r : ι → ℝ) : Set (Packets σ r) :=
  {g | ∀ j, ‖g j‖ ≤ tolerance (r j)}

/-- Bounds on the scalar data alone, at all possible errors in the tube. -/
structure Levels (N : ℕ) (H : ℝ) : Prop where
  sign : ∀ i < N, (θ i)^2 = 1
  value_le : ∀ i < N, w.value i ≤ H
  base : ∀ i < N, ∀ g ∈ Tube σ r, energy ν β (replaceV (low i) (w.base i) 0) g ≤ H

variable {low θ w}

theorem Scale.partial_cost (s : w.Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    {n : ℕ} (hn : n ≤ N) : cost n (fun i => 2 * B ^ 2 * ρ i) ≤ 1 := by
  refine le_trans ?_ s.total
  exact sum_le_sum_of_subset_of_nonneg (range_mono hn) fun i hi _ =>
    mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (s.unit i (mem_range.mp hi)).le

theorem Scale.controls (s : w.Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    {n : ℕ} (hn : n ≤ N)
    (he : ∀ i < n, β + energy ν β 0 (w.trajectory hβ hp hT low θ i 0) + 1 ≤ B) :
    Controls n (packed ρ (w.duration hβ hp hT low θ) (w.fieldValue hβ hp hT low θ))
      (fun i => 2 * B ^ 2 * ρ i) := by
  refine packed_controls s.one (fun i hi => (s.unit i (hi.trans_le hn)).le)
    (fun i _ => ⟨(w.duration_mem hβ hp hT low θ i).1,
      (w.duration_mem hβ hp hT low θ i).2.trans s.time⟩) ?_
  intro i hi t ht
  have ht' := Icc_subset_Icc_right (w.duration_mem hβ hp hT low θ i).2 ht
  exact (stiffness_le_of_energy hβ
    ((w.trajectory_solves hβ hp hT low θ i).energy_le (hp i) ht')).trans (he i hi)

theorem Scale.errors_mem (s : w.Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    (v : w.Levels (ν := ν) (β := β) low θ N H) (hH : β + H + 1 ≤ B)
    {n : ℕ} (hn : n ≤ N) : w.errors hβ hp hT low θ n ∈ Tube σ r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he (i : ℕ) (hi : i < n) :
        β + energy ν β 0 (w.trajectory hβ hp hT low θ i 0) + 1 ≤ B := by
      have h := hi.trans_le hn
      rw [trajectory_initial,energy_assemble]
      exact le_trans (add_le_add (add_le_add le_rfl
        (restored_energy_le _ _ _ (v.sign i h) (v.value_le i h)
          (v.base i h _ (ih i hi h.le)))) le_rfl) hH
    rw [errors_eq,state_zero]
    intro j
    exact hsmall_sup (w.regular hβ hp hT low θ) (s.controls hβ hp hT hn he)
      (s.partial_cost hn) s.size (s.wide j) (s.centre j) (s.seed j)

theorem continuous_in_tube {X : Type*} [TopologicalSpace X] {u : X → Candidate σ r}
    (hs : ∀ x, (u x).Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    (hv : ∀ x, (u x).Levels (ν := ν) (β := β) low θ N H)
    (hH : β + H + 1 ≤ B)
    (hbase : ∀ i ≤ N, Continuous (fun x => (u x).base i))
    (hvalue : ∀ i ≤ N, Continuous (fun x => (u x).value i))
    (hclock : ∀ i < N, ContinuousOn (fun p : X × Packets σ r => (u p.1).clock i p.2)
      {p | p.2 ∈ Tube σ r}) :
    (∀ i < N, Continuous (fun x => (u x).arcs hβ hp hT low θ i)) ∧
    (∀ i ≤ N, Continuous (fun x => (u x).errors hβ hp hT low θ i)) :=
  continuous_errors hβ hp hT low θ (fun _ => {p | p.2 ∈ Tube σ r})
    hbase hvalue hclock (fun _i hi x => (hs x).errors_mem hβ hp hT (hv x) hH hi.le)

end Candidate

end Kirchhoff.Weights.Cluster
