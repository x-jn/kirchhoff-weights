module

public import Weights.ClusterRealization
public import Weights.ClusterSignal

@[expose] public section

/-!
# Bounds for passive packets throughout every matched flight

The global history estimate gives a uniform bound at intermediate
times on the entire parameter ball. The central solution has its
frequency-independent local estimate from the scalar oscillator.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (Control factor factor_nonneg)

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T C t ε : ℝ} {ρ D a : ℕ → ℝ} {N i : ℕ}

namespace Candidate

variable (hβ : 0 ≤ β) (hp : ∀ i, dissipative ν (phase σ r (ρ i))) (hT : 0 ≤ T)
  (low : ℕ → ι) (θ : ℕ → ℝ) (w : Candidate σ r)

theorem central_initial (i : ℕ) :
    central (w.trajectory hβ hp hT low θ i 0) = w.state hβ hp hT low θ i := by
  rw [trajectory_initial,errors_eq,central_reconstructed]

theorem follows (hd : ∀ i < N, 0 < w.duration hβ hp hT low θ i)
    (hj : ∀ i < N, w.arrival hβ hp hT low θ i = w.trajectory hβ hp hT low θ (i+1) 0)
    (j : ι) (q : Band (σ j) (r j)) :
    Solves N (packed ρ (w.duration hβ hp hT low θ) (w.fieldValue hβ hp hT low θ))
      q (w.seed ν β low θ j)
      (fun i t => w.trajectory hβ hp hT low θ i (w.duration hβ hp hT low θ i * t) j q) := by
  let Z := w.trajectory hβ hp hT low θ
  have hA (i : ℕ) : OnArc ν β (phase σ r (ρ i)) (Z i)
      (Icc 0 (w.duration hβ hp hT low θ i)) :=
    (w.trajectory_solves hβ hp hT low θ i).mono
      (Icc_subset_Icc_right (w.duration_mem hβ hp hT low θ i).2)
  refine solves_packed (Y := fun i u => Z i u j q) hd ?_ ?_ ?_ ?_
  · unfold Z
    rw [trajectory_initial,state_zero,errors_zero,assemble_apply]
    exact add_zero _
  · intro i hi
    have he : Z i (w.duration hβ hp hT low θ i) = Z (i+1) 0 := hj i hi
    rw [he]
  · exact fun i _ _ ht => ((hA i).pointwise ht j q).continuousWithinAt
  intro i _ u hu
  apply ((hA i).pointwise (Ico_subset_Icc_self hu) j q).mono_of_mem_nhdsWithin
  exact Filter.mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc_left hu.1)

theorem oscillation_bound (hd : ∀ i < N, 0 < w.duration hβ hp hT low θ i)
    (hj : ∀ i < N, w.arrival hβ hp hT low θ i = w.trajectory hβ hp hT low θ (i+1) 0)
    (ha : Controls N (packed ρ (w.duration hβ hp hT low θ) (w.fieldValue hβ hp hT low θ)) a)
    (hA : cost N a ≤ 1) (hC : 1 ≤ C)
    {j : ι} (hr : 14*C ≤ r j) (hσ : ‖σ j‖ + 2 ≤ C * r j)
    (h0 : ‖w.seed ν β low θ j‖ ≤ C)
    (hi : i < N) (ht : t ∈ Icc 0 (w.duration hβ hp hT low θ i)) :
    ‖oscillation (w.trajectory hβ hp hT low θ i t) j‖ ≤ tolerance (r j) := by
  refine (ContinuousMap.norm_le _ (tolerance_pos _).le).mpr ?_
  intro q
  let D := w.duration hβ hp hT low θ i
  have hd' := hd i hi
  have hu : t/D ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 hd'.le,(div_le_one hd').mpr ht.2⟩
  have hh := ((w.follows hβ hp hT low θ hd hj j q).hsmall
    (w.follows hβ hp hT low θ hd hj j (centre σ r j)) ha hA hC hr hσ h0 q.property).1 i hi _ hu
  simp only [Pi.sub_apply,show w.duration hβ hp hT low θ i * (t/D) = t by
    exact mul_div_cancel₀ t hd'.ne'] at hh
  exact hh

theorem passive_trace (hd : ∀ i < N, 0 < w.duration hβ hp hT low θ i)
    (hj : ∀ i < N, w.arrival hβ hp hT low θ i = w.trajectory hβ hp hT low θ (i+1) 0)
    (ha : Controls N (packed ρ (w.duration hβ hp hT low θ) (w.fieldValue hβ hp hT low θ)) a)
    (hA : cost N a ≤ 1) (hC : 1 ≤ C)
    {j : ι} (hr : 14*C ≤ r j) (hσ : ‖σ j‖ + 2 ≤ C * r j) (hδ : 0 ≤ (σ j).2)
    (h0 : ‖w.seed ν β low θ j‖ ≤ C) (hε : tolerance (r j) ≤ ε)
    (hi : i < N) (ht : t ∈ Icc 0 (w.duration hβ hp hT low θ i))
    (hρ : 0 ≤ ρ i)
    (hc : Control H T (w.fieldValue hβ hp hT low θ i))
    (hz : ‖w.state hβ hp hT low θ i j‖ ≤ ε) :
    ‖central (w.trajectory hβ hp hT low θ i t) j‖ +
      ‖oscillation (w.trajectory hβ hp hT low θ i t) j‖ ≤ (factor H T + 1)*ε := by
  have hu := Icc_subset_Icc_right (w.duration_mem hβ hp hT low θ i).2 ht
  have hc' : Control H T (rigidity ν β (w.trajectory hβ hp hT low θ i)) := hc
  have hz' : ‖w.trajectory hβ hp hT low θ i 0 j (centre σ r j)‖ ≤ ε := by
    rw [← w.central_initial hβ hp hT low θ i] at hz
    exact hz
  rw [add_mul,one_mul]
  exact add_le_add
    (((w.trajectory_solves hβ hp hT low θ i).amplitude hc' (q := centre σ r j)
      (mul_nonneg hδ hρ) hu).trans (mul_le_mul_of_nonneg_left hz' (factor_nonneg hc.pos.le T)))
    ((w.oscillation_bound hβ hp hT low θ hd hj ha hA hC hr hσ h0 hi ht).trans hε)

end Candidate

end Kirchhoff.Weights.Cluster
