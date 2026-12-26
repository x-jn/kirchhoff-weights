module

public import Weights.ClusterTrace
public import Weights.ClusterDrift
public import Unified.StagePhysical
public import Damping.ArcsTransmission

@[expose] public section

/-!
# The reduced transfer of a marked oscillator

Although the stiffness uses all packets, its central projection solves
a scalar damped equation. The reduced transfer has determinant one.
The physical map restores the exact exponential factor on that flight.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory
open Kirchhoff.Cascade.Directions (asPair ofPairOp Op)
open Damping.Arcs (Rop Oop Damped extend extend_eq)
open Kirchhoff.Unified.Stage

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β T : ℝ} {ρ : ℕ → ℝ}

def dampingRatio (q : Param) := q.2 / (2 * q.1)

theorem ratio_eq {q : Param} (hq : 0 < q.1) (t : ℝ) :
    2 * (q.1 * t * dampingRatio q) = q.2 * t := by
  unfold dampingRatio
  field_simp

namespace Candidate

variable (hβ : 0 ≤ β) (hp : ∀ i, dissipative ν (phase σ r (ρ i))) (hT : 0 ≤ T)
  (low : ℕ → ι) (θ : ℕ → ℝ) (w : Candidate σ r)

def extended (i : ℕ) := extend T (w.fieldValue hβ hp hT low θ i)

def reduced (N : ℕ) (j : ι) (i : ℕ) : Op :=
  if i < N then ofPairOp (Rop (dampingRatio (σ j)) (w.extended hβ hp hT low θ i)
    ((σ j).1 * ρ i) (w.duration hβ hp hT low θ i)) else 1

def exponent (j : ι) (i : ℕ) :=
  (σ j).1 * ρ i * dampingRatio (σ j) * w.duration hβ hp hT low θ i

theorem extended_continuous (i : ℕ) : Continuous (w.extended hβ hp hT low θ i) := by
  have hc : ContinuousOn (w.fieldValue hβ hp hT low θ i) (Icc 0 T) :=
    (continuous_coefficient ν β).comp_continuousOn
      (w.trajectory_solves hβ hp hT low θ i).continuousOn
  refine hc.comp_continuous (f := fun u => max 0 (min u T)) (by fun_prop) ?_
  exact fun _ => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem reduced_det (N : ℕ) (j : ι) (i : ℕ) :
    (w.reduced hβ hp hT low θ N j i).det = 1 := by
  rw [reduced]
  split
  · exact Rop.det_plane (w.extended_continuous hβ hp hT low θ i)
      (w.duration_mem hβ hp hT low θ i).1 _ _
  change LinearMap.det ((1 : Op).toLinearMap) = 1
  rw [ContinuousLinearMap.toLinearMap_one, map_one]

theorem marked_damped (j : ι) (hq : 0 < (σ j).1) (i : ℕ) :
    Damped T ((σ j).1 * ρ i) ((σ j).1 * ρ i * dampingRatio (σ j))
      (w.extended hβ hp hT low θ i)
      (fun u => (central (w.trajectory hβ hp hT low θ i u) j).1)
      (fun u => (central (w.trajectory hβ hp hT low θ i u) j).2) := by
  intro u hu
  rw [Damping.Transfer.DampedAt,extended,Damping.Arcs.extend_eq _ hu,ratio_eq hq]
  exact (w.trajectory_solves hβ hp hT low θ i).central_deriv hu j

theorem arrival_central (j : ι) (hq : 0 < (σ j).1) {i N : ℕ} (hi : i < N) :
    central (w.arrival hβ hp hT low θ i) j =
      asPair (Passive.physical (w.reduced hβ hp hT low θ N j)
        (w.exponent hβ hp hT low θ j) i (asPair.symm (w.state hβ hp hT low θ i j))) := by
  have he := (w.marked_damped hβ hp hT low θ j hq i).identify
    (w.extended_continuous hβ hp hT low θ i) rfl (w.duration_mem hβ hp hT low θ i)
  rw [w.central_initial hβ hp hT low θ i,Oop,neg_mul] at he
  rw [Passive.physical_apply,reduced,ite_eq_left hi,
    Cascade.Directions.ofPairOp_apply,ContinuousLinearEquiv.apply_symm_apply,
    map_smul,ContinuousLinearEquiv.apply_symm_apply]
  exact he

end Candidate

end Kirchhoff.Weights.Cluster
