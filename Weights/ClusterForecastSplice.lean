module

public import Weights.ClusterForecast

@[expose] public section

/-!
# Concatenation of a finite orbit and the predicted periods

The prefix and the added edge meet at the same node. Each retained
label starts from the incoming full packet there. A discarded label
has zero outgoing deviation, including at this node.
-/

noncomputable section

namespace Kirchhoff.Unified.Forecast.Packet

open MeasureTheory Set Weights.Cluster
open scoped Classical

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
    {A L u : ℕ} {B H : ℝ} {D ρ : ℕ → ℝ} {c : ℕ → ℝ → ℝ}
    {G : ℕ → Orbit ι}

def splice {α : Type*} (A L : ℕ) (f g : ℕ → α) (i : ℕ) : α :=
  if A ≤ i ∧ i < A+L then g (i-A) else f i

theorem splice_before {α : Type*} {i : ℕ} (hi : i < A) (L : ℕ) (f g : ℕ → α) :
    splice A L f g i = f i := ite_eq_right (fun h => hi.not_ge h.1)

theorem splice_after {α : Type*} (hu : u < L) (A : ℕ) (f g : ℕ → α) :
    splice A L f g (A+u) = g u := by
  rw [splice,ite_eq_left (by omega : A ≤ A + u ∧ A + u < A + L),Nat.add_sub_cancel_left]

def times (G : ℕ → Orbit ι) (u : ℕ) := (G u).duration
def fields (G : ℕ → Orbit ι) (u : ℕ) := (G u).coeff

theorem physical_splice (h : Physical B A D c) (hH : H ≤ B)
    (hG : ∀ u < L, (G u).Regular H) :
    Physical B (A+L) (splice A L D (times G)) (splice A L c (fields G)) := by
  constructor
  · intro i
    unfold splice
    split
    next hi => exact (hG _ (show i-A < L by omega)).control.time
    next => exact h.duration i
  · intro i
    unfold splice
    split
    next hi => exact (hG _ (show i-A < L by omega)).cont.continuousOn
    next => exact h.cont i
  · intro i hi
    unfold splice
    split
    next hi' => exact (hG _ (show i-A < L by omega)).time.2.trans hH
    next hi' => exact h.length i (by omega)
  · intro i hi
    unfold splice
    split
    next hi' => exact fun _ ht => ((hG _ (show i-A < L by omega)).control.abs ht).trans hH
    next hi' => exact h.bound i (by omega)
  · intro i hi
    unfold splice
    split
    next hi' => exact fun _ ht _ hv =>
      ((hG _ (show i-A < L by omega)).control.enlarge hH).increment ht hv
    next hi' => exact h.time i (by omega)

variable (h : Physical B A D c) (hH : H ≤ B)
    (hG : ∀ u < L, (G u).Regular H)

theorem transfer_before (hu : u ≤ A) (ρ : ℕ → ℝ) (q : Param) :
    transfer ((physical_splice h hH hG).regular ρ) q u = transfer (h.regular ρ) q u := by
  apply ContinuousLinearMap.ext
  intro z
  apply node_congr
  intro j hj t _
  have hj' := hj.trans_le hu
  simp only [packed,splice_before hj']

variable {b : Scale σ r} {s : State σ r} {P Q : Parameter → Orbit ι} {n : ℕ}

theorem trajectory_transfer (hG : ∀ u < L, (leg b P Q s n u).Regular H)
    (hρ : ∀ u < L, ρ (A+u) = b.ρ)
    {z : ι → Pair} {i : ι} (hi : i ∈ b.old) (q : Band (σ i) (r i))
    (h₀ : s.z i q = transfer (h.regular ρ) q A (z i))
    (hu : u ≤ L) :
    (trajectory b P Q s n u).z i q =
      transfer ((physical_splice h hH hG).regular ρ) q (A+u) (z i) := by
  induction u with
  | zero =>
    rw [trajectory_zero,Nat.add_zero,h₀,transfer_before h hH hG le_rfl]
  | succ u ih =>
    rw [trajectory_retained hi,← Nat.add_assoc,transfer_succ,
      ContinuousLinearMap.comp_apply,← ih (Nat.le_of_succ_le hu)]
    have hu' : u < L := hu
    change Weights.Cluster.step (kernel_regular b (leg b P Q s n u)
      (leg b P Q s n u).duration) q 0 ((trajectory b P Q s n u).z i q) = _
    unfold Weights.Cluster.step
    apply node_congr
    intro j _ t _
    simp only [packed,splice_after hu',times,fields,hρ u hu',profile,ite_eq_left (hG u hu').cont]

theorem trajectory_oscillation (hG : ∀ u < L, (leg b P Q s n u).Regular H)
    (hρ : ∀ u < L, ρ (A+u) = b.ρ)
    {z : ι → Pair} {i : ι} (hi : i ∈ b.old)
    (h₀ : ∀ q : Band (σ i) (r i), s.z i q = transfer (h.regular ρ) q A (z i))
    (hu : u ≤ L) :
    oscillation (trajectory b P Q s n u).z i =
      deviations ((physical_splice h hH hG).regular ρ) (σ i) (r i) (z i) (A+u) := by
  apply ContinuousMap.ext
  intro q
  change (trajectory b P Q s n u).z i q - (trajectory b P Q s n u).z i (centre σ r i) = _
  rw [trajectory_transfer h hH hG hρ hi q (h₀ q) hu,
    trajectory_transfer h hH hG hρ hi (centre σ r i) (h₀ _) hu]
  rfl

end Kirchhoff.Unified.Forecast.Packet
