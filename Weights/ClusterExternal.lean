module

public import Weights.ClusterPackets
public import Weights.ClusterFlux

@[expose] public section

/-!
# Active and external parts of the packet parameters

Every packet contributes its entire correction to the external
part. These corrections cancel in a difference between readings
on two adjacent edges.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open scoped Classical

variable {ι : Type*} {Ω : ι → Type*}

def activeX (A : Finset ι) (z : ι → Pair) := ∑ j ∈ A, (z j).1^2

def activeV (A : Finset ι) (z : ι → Pair) := ∑ j ∈ A, (z j).2^2

def activeFlux (A : Finset ι) (p z : ι → Pair) :=
  ∑ j ∈ A, 2 * (z j).1 * ((p j).1 * (z j).2)

def activeRate (A : Finset ι) (p z : ι → Pair) := 2 * ∑ j ∈ A, (p j).2 * (z j).2^2

variable [Fintype ι] [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]

def externalX (A : Finset ι) (z : ι → Pair) (h : Curves Ω) :=
  strain ν z h - activeX A z

def externalV (A : Finset ι) (z : ι → Pair) (h : Curves Ω) :=
  kinetic ν z h - activeV A z

def parameters (A : Finset ι) (β : ℝ) (z : ι → Pair) (h : Curves Ω) : Pair :=
  (β + externalX ν A z h,
    energy ν β z h - externalV ν A z h - potential β (externalX ν A z h))

theorem externalX_eq (A : Finset ι) (z : ι → Pair) (h : Curves Ω) :
    externalX ν A z h = activeX Aᶜ z +
      ∑ j, (moment (ν j) (z j).1 (first (h j)) - (z j).1^2) := by
  rw [externalX,activeX,activeX,sum_sub_distrib,strain,
    ← sum_add_sum_compl A (fun j => (z j).1 ^ 2)]
  ring

theorem externalV_eq (A : Finset ι) (z : ι → Pair) (h : Curves Ω) :
    externalV ν A z h = activeV Aᶜ z +
      ∑ j, (moment (ν j) (z j).2 (second (h j)) - (z j).2^2) := by
  rw [externalV,activeV,activeV,sum_sub_distrib,kinetic,
    ← sum_add_sum_compl A (fun j => (z j).2 ^ 2)]
  ring

theorem external_readings (A B : Finset ι) (z : ι → Pair) (h : Curves Ω) :
    externalX ν A z h - externalX ν B z h = activeX Aᶜ z - activeX Bᶜ z ∧
    externalV ν A z h - externalV ν B z h = activeV Aᶜ z - activeV Bᶜ z := by
  rw [externalX_eq,externalX_eq,externalV_eq,externalV_eq]
  exact ⟨add_sub_add_right_eq_sub ..,add_sub_add_right_eq_sub ..⟩

theorem parameters_coefficient (A : Finset ι) (β : ℝ) (z : ι → Pair) (h : Curves Ω) :
    (parameters ν A β z h).1 + activeX A z = coefficient ν β (assemble z h) := by
  change β + (strain ν z h - activeX A z) + activeX A z = _
  rw [coefficient,strain_assemble,add_assoc,sub_add_cancel]

theorem parameters_energy (A : Finset ι) (β : ℝ) (z : ι → Pair) (h : Curves Ω) :
    (parameters ν A β z h).2 = activeV A z +
      potential (parameters ν A β z h).1 (activeX A z) := by
  unfold parameters energy externalX externalV potential
  dsimp only
  ring

variable {σ : ι → Param} {r : ι → ℝ}

def reading (ν : ∀ j, Measure (Band (σ j) (r j))) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (β : ℝ) (Z : Packets σ r) : Pair :=
  parameters ν A β (central Z) (oscillation Z)

theorem reading_fst (ν : ∀ j, Measure (Band (σ j) (r j))) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (β : ℝ) (Z : Packets σ r) :
    (reading ν A β Z).1 = coefficient ν β Z - activeX A (central Z) := by
  have h := parameters_coefficient ν A β (central Z) (oscillation Z)
  rw [assemble_central] at h
  exact eq_sub_of_add_eq h

theorem reading_snd (ν : ∀ j, Measure (Band (σ j) (r j))) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (β : ℝ) (Z : Packets σ r) :
    (reading ν A β Z).2 = activeV A (central Z) +
      potential (reading ν A β Z).1 (activeX A (central Z)) :=
  parameters_energy ν _ _ _ _

def externalFlux (ν : ∀ j, Measure (Band (σ j) (r j))) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (p Z : Packets σ r) :=
  flux ν p Z - activeFlux A (central p) (central Z)

end Kirchhoff.Weights.Cluster
