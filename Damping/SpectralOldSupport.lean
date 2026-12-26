module

public import Damping.UniquenessPad
public import Weights.ClusterTrialCompare

@[expose] public section

/-!
# Enlarging the finite support of an old arc

The packet equation, both velocity and position moments, and the
entire dissipation integral remain exact under zero extension. The
additional oscillators see the original coefficient and start at zero.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster.Extension
open MeasureTheory Set
open Damping.Clusters.Narrow (pad pad_in pad_out sum_pad)
open scoped Classical

variable {ι : Type*} {Ω : ι → Type*} [∀ i, TopologicalSpace (Ω i)]
    {I J : Finset ι}

abbrev Family (Ω : ι → Type*) [∀ i, TopologicalSpace (Ω i)] (I : Finset ι) :=
  Curves (fun i : I => Ω i.val)

def lift (I J : Finset ι) (f : Family Ω I) : Family Ω J :=
  fun j => pad I f j.val

def base (I J : Finset ι) (z : I → Pair) (j : J) : Pair :=
  if hj : j.val ∈ I then z ⟨j.val,hj⟩ else 0

@[simp] theorem lift_in (f : Family Ω I) (j : J) (hj : j.val ∈ I) :
    lift I J f j = f ⟨_,hj⟩ := pad_in I f _ hj

@[simp] theorem lift_out (f : Family Ω I) (j : J) (hj : j.val ∉ I) :
    lift I J f j = 0 := pad_out I f _ hj

@[simp] theorem base_in (z : I → Pair) (j : J) (hj : j.val ∈ I) :
    base I J z j = z ⟨_,hj⟩ := dite_eq_left hj

@[simp] theorem base_out (z : I → Pair) (j : J) (hj : j.val ∉ I) :
    base I J z j = 0 := dite_eq_right hj

theorem lift_assemble (z : I → Pair) (f : Family Ω I) :
    lift I J (assemble z f) = assemble (base I J z) (lift I J f) := by
  funext j
  apply ContinuousMap.ext
  intro q
  by_cases hj : j.val ∈ I <;> simp [hj]

theorem lift_sum (h : I ⊆ J) (g : ∀ i, C(Ω i, Pair) → ℝ) (hg : ∀ i, g i 0 = 0)
    (f : Family Ω I) :
    (∑ j : J, g j.val (lift I J f j)) = ∑ i : I, g i.val (f i) := by
  have he : pad (Ω := Ω) J (lift I J f) = pad I f := by
    funext j
    by_cases hj : j ∈ J
    · rw [pad_in _ _ _ hj]
      rfl
    rw [pad_out _ _ _ hj,pad_out _ _ _ (fun hj' => hj (h hj'))]
  rw [← sum_pad J g hg,he,sum_pad I g hg]

variable [∀ i, CompactSpace (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [∀ i, OpensMeasurableSpace (Ω i)] (ν : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (ν i)]

abbrev law (I : Finset ι) (i : I) := ν i.val

theorem lift_strain (h : I ⊆ J) (f : Family Ω I) :
    strain (law ν J) 0 (lift I J f) = strain (law ν I) 0 f  := by
  rw [strain_zero,strain_zero]
  exact lift_sum h (fun i x => average (ν i) (first x * first x)) (by simp) f

theorem lift_kinetic (h : I ⊆ J) (f : Family Ω I) :
    kinetic (law ν J) 0 (lift I J f) = kinetic (law ν I) 0 f := by
  rw [kinetic_zero,kinetic_zero]
  exact lift_sum h (fun i x => average (ν i) (second x * second x)) (by simp) f

variable {β : ℝ} {Z : ℝ → Family Ω I} {B : Set ℝ}

theorem lift_energy (h : I ⊆ J) (z : I → Pair) (f : Family Ω I) :
    energy (law ν J) β (base I J z) (lift I J f) = energy (law ν I) β z f := by
  rw [← energy_assemble, ← lift_assemble, energy_zero, lift_kinetic ν h, lift_strain ν h,
    ← energy_zero,energy_assemble]

theorem lift_coefficient (h : I ⊆ J) (f : Family Ω I) :
    coefficient (law ν J) β (lift I J f) = coefficient (law ν I) β f := by
  rw [coefficient,coefficient,lift_strain ν h]

theorem lift_dissipation (h : I ⊆ J) (p : Curves Ω) (f : Family Ω I) :
    dissipation (law ν J) (fun j => p j.val) (lift I J f) =
      dissipation (law ν I) (fun i => p i.val) f := by
  rw [dissipation,dissipation]
  exact congrArg (2 * ·) (lift_sum h
    (fun i x => average (ν i) (second (p i) * (second x * second x))) (by simp) f)

theorem lift_loss (h : I ⊆ J) (p : Curves Ω) (Z : ℝ → Family Ω I) (a b : ℝ) :
    loss (law ν J) (fun j => p j.val) (fun t => lift I J (Z t)) a b =
      loss (law ν I) (fun i => p i.val) Z a b := by
  simp only [loss,lift_dissipation ν h]

theorem lift_motion (h : I ⊆ J) (p : Curves Ω)
    (hm : OnArc (law ν I) β (fun i => p i.val) Z B) :
    OnArc (law ν J) β (fun j => p j.val) (fun t => lift I J (Z t)) B := by
  intro t ht
  refine hasDerivWithinAt_pi.mpr ?_
  intro j
  rw [field,lift_coefficient ν h]
  by_cases hj : j.val ∈ I
  · have he : (fun s => lift I J (Z s) j) = fun s => Z s ⟨j.val,hj⟩ :=
      funext fun _ => lift_in _ _ hj
    rw [he]
    convert hm.at_label ht (⟨j.val,hj⟩ : I) using 1
    apply ContinuousMap.ext
    intro q
    simp only [field,frozen_apply,lift_in _ _ hj]
  have he : (fun s => lift I J (Z s) j) = fun _ : ℝ => (0 : C(Ω j.val, Pair)) :=
    funext fun _ => lift_out _ _ hj
  rw [he]
  convert hasDerivWithinAt_const (x := t) B (0 : C(Ω j.val, Pair)) using 1
  apply ContinuousMap.ext
  intro q
  simp [frozen_apply,hj]

end Kirchhoff.Weights.Cluster.Extension

