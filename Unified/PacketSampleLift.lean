module

public import Unified.PacketSampleJump
public import Damping.SpectralOldSupport

@[expose] public section

/-!
# Extension by zero preserves both readings of a retained edge
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster.Extension

open Finset MeasureTheory Cascade
open Unified.Stage.Restore (support)

variable {Ω : Label → Type*} [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
    [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    {M N : ℕ} {A : Finset Label}

theorem lift_active (h : support M ⊆ support N) (ha : A ⊆ support M)
    (x : support M → Pair) (v : Pair → ℝ) :
    ∑ j ∈ retained N A, v (base (support M) (support N) x j) =
      ∑ j ∈ retained M A, v (x j) := by
  have hh : A ⊆ support N := fun _ hj => h (ha hj)
  refine (retained_sum hh (g := fun l => v (byLabel x l)) ?_).trans
    (retained_sum ha (f := fun j => v (x j)) (g := fun l => v (byLabel x l))
      (fun j _ => by rw [byLabel_apply])).symm
  intro j hj
  rw [base_in x j (ha hj),byLabel,dite_eq_left (ha hj)]

theorem lift_parameters (h : support M ⊆ support N) (ha : A ⊆ support M)
    (β : ℝ) (x : support M → Pair) (f : Family Ω (support M)) :
    parameters (law ν (support N)) (retained N A) β (base (support M) (support N) x)
        (lift (support M) (support N) f) =
      parameters (law ν (support M)) (retained M A) β x f := by
  have hx : activeX (retained N A) (base (support M) (support N) x) =
      activeX (retained M A) x := lift_active h ha x (fun u => u.1^2)
  have hv : activeV (retained N A) (base (support M) (support N) x) =
      activeV (retained M A) x := lift_active h ha x (fun u => u.2^2)
  have hs : strain (law ν (support N)) (base (support M) (support N) x)
      (lift (support M) (support N) f) = strain (law ν (support M)) x f := by
    rw [← strain_assemble,← lift_assemble,lift_strain ν h,strain_assemble]
  have hk : kinetic (law ν (support N)) (base (support M) (support N) x)
      (lift (support M) (support N) f) = kinetic (law ν (support M)) x f := by
    rw [← kinetic_assemble,← lift_assemble,lift_kinetic ν h,kinetic_assemble]
  rw [parameters,parameters,externalX,externalX,externalV,externalV,hs,hk,hx,hv,lift_energy ν h]

end Kirchhoff.Weights.Cluster.Extension
