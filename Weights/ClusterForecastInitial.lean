module

public import Weights.ClusterForecast

@[expose] public section

/-!
# Initial and retained data for one extra edge

Zero extension is on the label set, never in the frequency variable.
Only the outgoing reading is truncated at the joining middle.
-/

noncomputable section

namespace Kirchhoff.Unified.Forecast.Packet

open MeasureTheory Set Weights.Cluster
open scoped Classical

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}

abbrev Slice (σ : ι → Param) (r : ι → ℝ) (I : Finset ι) :=
  Packets (fun j : I => σ j.val) (fun j => r j.val)

def initial (b : Scale σ r) (I : Finset ι) (Z : Slice σ r I) (E : ℝ) : State σ r :=
  ⟨fun j => if hj : j ∈ I ∧ j ∈ b.old then Z ⟨j,hj.1⟩ else 0, E⟩

def retainedError (b : Scale σ r) (s : State σ r) (i : ι) : C(Band (σ i) (r i),Pair) :=
  if i ∈ b.old then oscillation s.z i else 0

def retainedPoint (b : Scale σ r) (s : State σ r) (i : ι) : Pair :=
  if i ∈ b.old then central s.z i else 0

def newMass (b : Scale σ r) (I : Finset ι) (s : State σ r) (h : Slice σ r I) : ℝ :=
  ∑ j : I, r j.val * ‖h j - retainedError b s j.val‖

variable {b : Scale σ r} {i : ι} {I : Finset ι}

theorem initial_in (h : b.old ⊆ I) (hi : i ∈ b.old) (Z : Slice σ r I) (E : ℝ) :
    (initial b I Z E).z i = Z ⟨i,h hi⟩ := dite_eq_left ⟨h hi,hi⟩

theorem initial_off (hi : i ∉ b.old) (Z : Slice σ r I) (E : ℝ) :
    (initial b I Z E).z i = 0 := dite_eq_right (fun h => hi h.2)

theorem initial_error (h : b.old ⊆ I) (hi : i ∈ b.old) (Z : Slice σ r I) (E : ℝ) :
    retainedError b (initial b I Z E) i = oscillation Z ⟨i,h hi⟩ := by
  rw [retainedError,ite_eq_left hi]
  apply ContinuousMap.ext
  intro q
  change (initial b I Z E).z i q - (initial b I Z E).z i (centre σ r i) = _
  rw [initial_in h hi]
  rfl

theorem initial_point (h : b.old ⊆ I) (hi : i ∈ b.old) (Z : Slice σ r I) (E : ℝ) :
    retainedPoint b (initial b I Z E) i = central Z ⟨i,h hi⟩ := by
  rw [retainedPoint,ite_eq_left hi,central,initial_in h hi]
  rfl

theorem newMass_nonneg (hr : ∀ j ∈ I, 0 ≤ r j) (b : Scale σ r) (s : State σ r)
    (h : Slice σ r I) : 0 ≤ newMass b I s h :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hr j.val j.property) (norm_nonneg _)

theorem unweighted (hr : ∀ j ∈ I, 1 ≤ r j) (b : Scale σ r) (s : State σ r)
    (h : Slice σ r I) :
    ∑ j : I, ‖h j - retainedError b s j.val‖ ≤ newMass b I s h :=
  Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _) (hr j.val j.property)

end Kirchhoff.Unified.Forecast.Packet
