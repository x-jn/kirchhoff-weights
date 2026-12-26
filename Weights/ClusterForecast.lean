module

public import Weights.ClusterTransition
public import Unified.ForecastFrame

@[expose] public section

/-!
# Auxiliary iteration on all frequencies of the retained labels

The state records the true continuous packets and one energy, including
the active energy. The source and target use a common physical unit.
The active velocities on a period include its omitted low velocity.
-/

noncomputable section

namespace Kirchhoff.Unified.Forecast.Packet

open MeasureTheory Set Weights.Cluster
open scoped Classical

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}

structure Scale (σ : ι → Param) (r : ι → ℝ) where
  β : ℝ
  old : Finset ι
  ρ : ℝ
  ν : ∀ i, Measure (Band (σ i) (r i))
  probability : ∀ i, IsProbabilityMeasure (ν i)

attribute [instance] Scale.probability

structure State (σ : ι → Param) (r : ι → ℝ) where
  z : Packets σ r
  energy : ℝ

def freq (b : Scale σ r) (q : Param) : ℝ := q.1 * b.ρ
def drag (b : Scale σ r) (q : Param) : ℝ := q.2 * b.ρ / 2
def Scale.d (b : Scale σ r) (i : ι) : ℝ := drag b (σ i)

def component (b : Scale σ r) (f : Pair → ℝ) (z : Packets σ r) : ℝ :=
  ∑ i ∈ b.old, ∫ q, f (z i q) ^ 2 ∂b.ν i

def view (b : Scale σ r) (s : State σ r) : Parameter :=
  values b.β s.energy (component b Prod.fst s.z) (component b Prod.snd s.z)

/-- The fallback gives a total definition outside the parameter region.
For every regular period the coefficient is unchanged. -/
def profile (p : Orbit ι) := if Continuous p.coeff then p.coeff else fun _ => (0 : ℝ)

theorem profile_continuous (p : Orbit ι) : Continuous (profile p) := by
  unfold profile
  split
  · assumption
  · exact continuous_const

theorem kernel_regular (b : Scale σ r) (p : Orbit ι) (t : ℝ) :
    Regular (packed (fun _ => b.ρ) (fun _ => t) (fun _ => profile p)) := by
  intro _
  exact (continuous_generator.comp ((continuous_const.prodMk (continuous_const.mul
    ((profile_continuous p).comp (continuous_const.mul continuous_id)))).const_smul b.ρ)).continuousOn

def trace (b : Scale σ r) (p : Orbit ι) (s : State σ r) (i : ι) (t : ℝ) :
    C(Band (σ i) (r i), Pair) :=
  ⟨fun q => Weights.Cluster.step (kernel_regular b p t) q.val 0 (s.z i q),
    ((continuous_step (kernel_regular b p t) 0).comp continuous_subtypeVal).clm_apply
      (s.z i).continuous⟩

def passiveV (b : Scale σ r) (p : Orbit ι) (s : State σ r) (i : ι) (t : ℝ)
    (q : Band (σ i) (r i)) : ℝ := (trace b p s i t q).2

def passiveRate (b : Scale σ r) (p : Orbit ι) (s : State σ r) (t : ℝ) : ℝ :=
  4 * ∑ i ∈ b.old, ∫ q, drag b q.val * (passiveV b p s i t q)^2 ∂b.ν i

def charge (b : Scale σ r) (p : Orbit ι) (s : State σ r) : ℝ :=
  ∫ t in (0:ℝ)..p.duration, Damping.Arcs.rate p.active b.d p.v t + passiveRate b p s t

def step (b : Scale σ r) (P : Parameter → Orbit ι) (s : State σ r) : State σ r :=
  let p := P (view b s)
  ⟨fun i => if i ∈ b.old then trace b p s i p.duration else 0, s.energy - charge b p s⟩

def trajectory (b : Scale σ r) (P Q : Parameter → Orbit ι) (s : State σ r) :=
  run (step b P) (step b Q) s

def natural (b : Scale σ r) (P : Parameter → Orbit ι) (s : State σ r) :=
  qNat (view b) (step b P) s

def params (b : Scale σ r) (P Q : Parameter → Orbit ι) (s : State σ r) :=
  qAt (view b) (step b P) (step b Q) s

def leg (b : Scale σ r) (P Q : Parameter → Orbit ι) (s : State σ r) (n u : ℕ) :=
  mark P Q n u (params b P Q s n u)

def forecastLoss (b : Scale σ r) (P Q : Parameter → Orbit ι) (s : State σ r) (n u : ℕ) :=
  charge b (leg b P Q s n u) (trajectory b P Q s n u)

open Damping.Extension (update update_succ)

variable {b : Scale σ r} {s : State σ r} {i : ι}

@[simp] theorem trajectory_zero (b : Scale σ r) (P Q : Parameter → Orbit ι)
    (s : State σ r) (n : ℕ) : trajectory b P Q s n 0 = s := run_zero ..

theorem trajectory_step (b : Scale σ r) (P Q : Parameter → Orbit ι)
    (s : State σ r) (n u : ℕ) :
    trajectory b P Q s n (u+1) = step b (mark P Q n u) (trajectory b P Q s n u) := by
  unfold trajectory mark
  rw [run_step]
  split <;> rfl

@[simp] theorem trajectory_flight (b : Scale σ r) (P Q : Parameter → Orbit ι)
    (s : State σ r) (n : ℕ) :
    trajectory b P Q s n (n+1) = step b Q (source (step b P) s n) :=
  run_flight ..

theorem trajectory_retained (hi : i ∈ b.old) (P Q : Parameter → Orbit ι)
    (s : State σ r) (n u : ℕ) :
    (trajectory b P Q s n (u+1)).z i =
      trace b (leg b P Q s n u) (trajectory b P Q s n u) i (leg b P Q s n u).duration := by
  rw [trajectory_step]
  simp only [step,ite_eq_left hi]
  rfl

theorem trajectory_new (hi : i ∉ b.old) (P Q : Parameter → Orbit ι)
    (s : State σ r) (n u : ℕ) :
    (trajectory b P Q s n (u+1)).z i = 0 := by
  rw [trajectory_step]
  simp only [step,ite_eq_right hi]

theorem energy_step (b : Scale σ r) (P Q : Parameter → Orbit ι)
    (s : State σ r) (n u : ℕ) :
    (trajectory b P Q s n (u+1)).energy =
      (trajectory b P Q s n u).energy - forecastLoss b P Q s n u := by
  rw [trajectory_step]
  rfl

theorem model_after (loss : ℕ → ℝ) {c : ℕ} {E : ℝ} (hs : s.energy = update E loss c)
    (b : Scale σ r) (P Q : Parameter → Orbit ι) (n u : ℕ) :
    update E (model loss (forecastLoss b P Q s n) c) (c+u) =
      (trajectory b P Q s n u).energy := by
  induction u with
  | zero =>
    rw [Nat.add_zero, model_before _ _ le_rfl, trajectory_zero, hs]
  | succ u ih =>
    rw [← Nat.add_assoc, update_succ, ih, energy_step]
    simp only [model, ite_eq_right (not_lt.mpr (Nat.le_add_right c u)), Nat.add_sub_cancel_left]

end Kirchhoff.Unified.Forecast.Packet
