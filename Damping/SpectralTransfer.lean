module

public import Damping.SpectralReadings
public import Damping.UniquenessPad
public import Weights.ClusterTransition
public import Weights.ClusterClock
public import Weights.PhaseDamped

@[expose] public section

/-!
# The centre equations as a single table of reduced transfers

The coefficient is the stiffness of the packet system. It can be
tested on an arbitrary frequency, in particular on a label that has
not yet entered the finite support. An actual packet and an external
test with the same frequency use exactly the same transfer.
-/

noncomputable section
namespace Damping.Clusters.Transfer
open Kirchhoff.Cascade Kirchhoff.Cascade.Directions
open Kirchhoff.Weights Kirchhoff.Weights.Cluster
open Kirchhoff.Unified.Stage
open Damping.Waits (freq nodeGen)
open MeasureTheory Set

variable {a R β T : ℝ} {S W : ℕ → ℝ} {p : ℕ → ℕ}
  {γ : ℝ → ℝ} {d : Label → ℝ} {I : Finset Label} {N : ℕ}

def table (a R β : ℝ) (γ : ℝ → ℝ) (d : Label → ℝ)
    (S W : ℕ → ℝ) (p : ℕ → ℕ) (N : ℕ) (P : ℕ → Old.Period) (j : Label) : ℕ → Op :=
  Damping.Transfer.plane (Damping.Transfer.reducedStep P a R (d j)
    (Real.sqrt β * γ (d j) / d j) S W p) N

theorem table_eq {P : ℕ → Old.Period} {u : ℕ} (hu : u < N) (j : Label) :
    table a R β γ d S W p N P j u =
      ofPairOp (Damping.Transfer.reduced (Real.sqrt β * γ (d j) / d j) (P u)
        (d j / freq R a (nodeGen S W p u))) :=
  Damping.Transfer.plane_eq _ hu

theorem shear_eq (β : ℝ) (γ : ℝ → ℝ) (x : ℝ) :
    dampingRatio (spectralParam β γ x) = Real.sqrt β * γ x / x := by
  simp only [dampingRatio,spectralParam,mul_assoc]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)

variable {r : I → ℝ} {ν : ∀ j, Measure (Band (Narrow.centres β γ d I j) (r j))}
    [∀ j, IsProbabilityMeasure (ν j)] {ρ : ℕ → ℝ}
    (hβ : 0 ≤ β) (hp : ∀ i, dissipative ν (phase (Narrow.centres β γ d I) r (ρ i)))
    (hT : 0 ≤ T) (low : ℕ → I) (θ : ℕ → ℝ)
    (w : Candidate (Narrow.centres β γ d I) r)

def periods (u : ℕ) : Old.Period :=
  Old.Period.ofPhysical (w.extended hβ hp hT low θ u) (w.duration hβ hp hT low θ u)

theorem table_centre (ht : ρ = timeUnit a R S W p) (j : I) :
    table a R β γ d S W p N (periods hβ hp hT low θ w) j.val =
      w.reduced hβ hp hT low θ N j := by
  funext u
  simp only [table,Damping.Transfer.plane,Damping.Transfer.reducedStep,
    Candidate.reduced,Narrow.centres,shear_eq,Arcs.Rop,periods]
  rw [show (spectralParam β γ (d j.val)).1 = d j.val from rfl,
    congrFun ht u,timeUnit,div_eq_mul_inv (d j.val)]

theorem exponent_centre (ht : ρ = timeUnit a R S W p) (j : I) (u : ℕ) (hd : d j.val ≠ 0) :
    w.exponent hβ hp hT low θ j u =
      (Real.sqrt β * γ (d j.val) / freq R a (nodeGen S W p u)) *
        w.duration hβ hp hT low θ u := by
  rw [Candidate.exponent,Narrow.centres,shear_eq,
    show (spectralParam β γ (d j.val)).1 = d j.val from rfl,congrFun ht u,timeUnit]
  congr 1
  field_simp

theorem table_det (j : Label) (u : ℕ) :
    (table a R β γ d S W p N (periods hβ hp hT low θ w) j u).det = 1 := by
  by_cases hu : u < N
  · rw [table_eq hu]
    exact Arcs.Rop.det_plane (w.extended_continuous hβ hp hT low θ u)
      (w.duration_mem hβ hp hT low θ u).1 _ _
  rw [table,Damping.Transfer.plane,ite_eq_right hu]
  change LinearMap.det ((1 : Op).toLinearMap) = 1
  rw [ContinuousLinearMap.toLinearMap_one,map_one]

end Damping.Clusters.Transfer
