module

public import Weights.ClusterSection
public import Weights.ClusterFeedback

@[expose] public section

/-!
# Spectral reconstruction driven by a candidate central path

A candidate specifies the central section coordinates, the energy at
each node, and the local rule selecting the time of flight once the
correction is known. Reconstruction supplies all corrections and all
the nonlinear trajectories.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}

/-- Coordinates before filling the single missing central velocity. -/
structure Candidate (σ : ι → Param) (r : ι → ℝ) where
  base : ℕ → ι → Pair
  value : ℕ → ℝ
  clock : ℕ → Packets σ r → ℝ

namespace Candidate

variable [Fintype ι] {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β T : ℝ} {ρ : ℕ → ℝ}
  (hβ : 0 ≤ β) (hp : ∀ i, dissipative ν (phase σ r (ρ i))) (hT : 0 ≤ T)
  (low : ℕ → ι) (θ : ℕ → ℝ) (w : Candidate σ r)

def seed (ν : ∀ j, Measure (Band (σ j) (r j))) [∀ j, IsProbabilityMeasure (ν j)]
    (β : ℝ) (low : ℕ → ι) (θ : ℕ → ℝ) (w : Candidate σ r) : ι → Pair :=
  restored ν (low 0) (θ 0) β (w.value 0) (w.base 0) 0

def rule (i : ℕ) (g : Packets σ r) : UnitArc Pair :=
  flight hβ (hp i) hT (ρ i) (w.clock i g)
    (sectionInput ν (low i) (θ i) β (w.value i) (w.base i) g)

def arcs : ℕ → UnitArc Pair :=
  reconstruct (w.seed ν β low θ) (w.rule hβ hp hT low θ)

def errors (i : ℕ) : Packets σ r :=
  responses σ r (w.seed ν β low θ) (w.arcs hβ hp hT low θ) i

def state (i : ℕ) : ι → Pair :=
  restored ν (low i) (θ i) β (w.value i) (w.base i) (w.errors hβ hp hT low θ i)

def duration (i : ℕ) : ℝ := clip T (w.clock i (w.errors hβ hp hT low θ i))

def trajectory (i : ℕ) : ℝ → Packets σ r :=
  flow hβ (hp i) hT (assemble (w.state hβ hp hT low θ i) (w.errors hβ hp hT low θ i))

def fieldValue (i : ℕ) (t : ℝ) : ℝ := coefficient ν β (w.trajectory hβ hp hT low θ i t)

theorem errors_zero : w.errors hβ hp hT low θ 0 = 0 := by
  funext j
  apply ContinuousMap.ext
  intro q
  exact deviation_zero (unpack_regular (w.arcs hβ hp hT low θ)) q (σ j) _

theorem state_zero : w.state hβ hp hT low θ 0 = w.seed ν β low θ := by
  rw [state,errors_zero]
  rfl

theorem duration_mem (i : ℕ) : w.duration hβ hp hT low θ i ∈ Icc 0 T :=
  clip_mem hT _

theorem trajectory_initial (i : ℕ) :
    w.trajectory hβ hp hT low θ i 0 =
      assemble (w.state hβ hp hT low θ i) (w.errors hβ hp hT low θ i) :=
  flow_zero _ _ _ _

theorem trajectory_solves (i : ℕ) :
    OnArc ν β (phase σ r (ρ i)) (w.trajectory hβ hp hT low θ i) (Icc 0 T) :=
  flow_solves _ _ _ _

theorem trajectory_energy (i : ℕ) (hθ : (θ i)^2 = 1)
    (hd : 0 ≤ w.value i - energy ν β (replaceV (low i) (w.base i) 0)
      (w.errors hβ hp hT low θ i) + (meanV ν (low i) (w.errors hβ hp hT low θ i))^2) :
    energy ν β 0 (w.trajectory hβ hp hT low θ i 0) = w.value i := by
  rw [trajectory_initial]
  exact sectionInput_energy ν (low i) (w.base i) _ hθ hd

theorem regular : Regular (packed ρ (w.duration hβ hp hT low θ) (w.fieldValue hβ hp hT low θ)) :=
  packed_regular ρ (fun i => (w.duration_mem hβ hp hT low θ i).1)
    (fun i => (continuous_coefficient ν β).comp_continuousOn
      ((w.trajectory_solves hβ hp hT low θ i).continuousOn.mono
        (Icc_subset_Icc_right (w.duration_mem hβ hp hT low θ i).2)))

theorem slice_arcs (i : ℕ) :
    slice (w.regular hβ hp hT low θ) i = w.arcs hβ hp hT low θ i := by
  conv_rhs => rw [arcs,reconstruct_eq]
  apply ContinuousMap.ext
  intro t
  rfl

/-- Formula hist with the kernels of the generated nonlinear trajectories. -/
theorem errors_eq (i : ℕ) :
    w.errors hβ hp hT low θ i =
      reconstructed (w.regular hβ hp hT low θ) σ r (w.state hβ hp hT low θ 0) i := by
  rw [state_zero]
  funext j
  apply deviations_congr
  intro n _ t ht
  rw [unpack,dite_eq_left (Ico_subset_Icc_self ht), ← slice_arcs]
  rfl

variable {X : Type*} [TopologicalSpace X] {N : ℕ} {u : X → Candidate σ r}

theorem continuous_errors (R : ℕ → Set (X × Packets σ r))
    (hbase : ∀ i ≤ N, Continuous (fun x => (u x).base i))
    (hvalue : ∀ i ≤ N, Continuous (fun x => (u x).value i))
    (hclock : ∀ i < N, ContinuousOn (fun p : X × Packets σ r => (u p.1).clock i p.2) (R i))
    (hR : ∀ i < N, ∀ x, (x, (u x).errors hβ hp hT low θ i) ∈ R i) :
    (∀ i < N, Continuous (fun x => (u x).arcs hβ hp hT low θ i)) ∧
    (∀ i ≤ N, Continuous (fun x => (u x).errors hβ hp hT low θ i)) := by
  have hz : Continuous (fun x => (u x).seed ν β low θ) :=
    continuous_restored ν (low 0) (θ 0) β (hvalue 0 (Nat.zero_le N))
      (hbase 0 (Nat.zero_le N)) continuous_const
  refine continuous_reconstruct (z := fun x => (u x).seed ν β low θ)
    (U := fun x => (u x).rule hβ hp hT low θ) R (continuous_pi_iff.mp hz) ?_ hR
  intro i hi
  rw [continuousOn_iff_continuous_domRestrict]
  have hx : Continuous (fun a : ↥(R i) => a.val.1) := continuous_subtypeVal.fst
  have hg : Continuous (fun a : ↥(R i) => a.val.2) := continuous_subtypeVal.snd
  exact continuous_section_flight hβ (hp i) hT (low i) (θ i) (ρ i)
    ((hvalue i hi.le).comp hx) ((hbase i hi.le).comp hx) hg (hclock i hi).domRestrict

end Candidate

end Kirchhoff.Weights.Cluster
