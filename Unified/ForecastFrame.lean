module

public import Unified.ForecastPath
public import Unified.ForecastProduct
public import Unified.ForecastOrbit
public import Unified.ForecastMass
public import Damping.ExtensionLoss

@[expose] public section

/-!
# The actual auxiliary iteration on an edge

At a node the parameter is computed from the energy and the retained
old pairs. The auxiliary loss integrates both the active velocities and
the evolving passive velocities, with their own damping, over the whole
selected period. A coordinate outside the old set is reset to zero.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Damping.Arcs
open Damping.Extension (update update_succ)
open Weights.Old (Period)
open scoped Classical

variable {ι : Type*}

def view (b : Scale ι) (s : State ι) := parameter b.old b.β s

/-- Passive data along the period, in its true edge time. -/
def trace (b : Scale ι) (p : Orbit ι) (s : State ι) (i : ι) (t : ℝ) : ℝ × ℝ :=
  advance (b.ρ i) (b.tilt i) (Period.ofPhysical p.coeff t) (s.z i)

def passiveV (b : Scale ι) (p : Orbit ι) (s : State ι) (i : ι) (t : ℝ) : ℝ :=
  (trace b p s i t).2

def charge (b : Scale ι) (p : Orbit ι) (s : State ι) : ℝ :=
  ∫ t in (0:ℝ)..p.duration, rate p.active b.d p.v t + rate b.old b.d (passiveV b p s) t

def step (b : Scale ι) (P : Parameter → Orbit ι) (s : State ι) : State ι :=
  let p := P (view b s)
  ⟨fun i => if i ∈ b.old then trace b p s i p.duration else 0, s.energy - charge b p s⟩

def trajectory (b : Scale ι) (P Q : Parameter → Orbit ι) (s : State ι) (n : ℕ) :=
  run (step b P) (step b Q) s n

def natural (b : Scale ι) (P : Parameter → Orbit ι) (s : State ι) :=
  qNat (view b) (step b P) s

def params (b : Scale ι) (P Q : Parameter → Orbit ι) (s : State ι) :=
  qAt (view b) (step b P) (step b Q) s

def mark (P Q : Parameter → Orbit ι) (n r : ℕ) :=
  if r < n then P else Q

def forecastLoss (b : Scale ι) (P Q : Parameter → Orbit ι) (s : State ι) (n r : ℕ) : ℝ :=
  charge b (mark P Q n r (params b P Q s n r)) (trajectory b P Q s n r)

variable {b : Scale ι} {s : State ι} {P Q : Parameter → Orbit ι} {n r : ℕ} {i : ι}

theorem step_old (hi : i ∈ b.old) (P : Parameter → Orbit ι) (s : State ι) :
    (step b P s).z i = advance (b.ρ i) (b.tilt i) (P (view b s)).period (s.z i) := by
  simp only [step,ite_eq_left hi]
  rfl

theorem step_new (hi : i ∉ b.old) (P : Parameter → Orbit ι) (s : State ι) :
    (step b P s).z i = 0 := by simp only [step,ite_eq_right hi]

@[simp] theorem trajectory_zero (b : Scale ι) (P Q : Parameter → Orbit ι)
    (s : State ι) (n : ℕ) : trajectory b P Q s n 0 = s := run_zero ..

theorem trajectory_step (b : Scale ι) (P Q : Parameter → Orbit ι)
    (s : State ι) (n r : ℕ) :
    trajectory b P Q s n (r+1) = step b (mark P Q n r) (trajectory b P Q s n r) := by
  unfold trajectory mark
  rw [run_step]
  split <;> rfl

@[simp] theorem trajectory_flight (b : Scale ι) (P Q : Parameter → Orbit ι)
    (s : State ι) (n : ℕ) :
    trajectory b P Q s n (n+1) = step b Q (source (step b P) s n) :=
  run_flight ..

theorem trajectory_old (hi : i ∈ b.old) (P Q : Parameter → Orbit ι)
    (s : State ι) (n r : ℕ) :
    (trajectory b P Q s n (r+1)).z i = advance (b.ρ i) (b.tilt i)
      (orbitAt (fun x => (P x).period) (fun x => (Q x).period) (params b P Q s n) n r)
      ((trajectory b P Q s n r).z i) := by
  rw [trajectory_step, step_old hi, orbitAt, mark]
  split <;> rfl

theorem energy_step (b : Scale ι) (P Q : Parameter → Orbit ι)
    (s : State ι) (n r : ℕ) :
    (trajectory b P Q s n (r+1)).energy =
      (trajectory b P Q s n r).energy - forecastLoss b P Q s n r := by
  rw [trajectory_step]
  rfl

/-- Splice the previous losses up to the shared middle with the forecast
on the new edge. This gives the model input for Stage.LossComparison. -/
def model (loss newLoss : ℕ → ℝ) (c u : ℕ) : ℝ :=
  if u < c then loss u else newLoss (u-c)

theorem model_before (loss newLoss : ℕ → ℝ) {c u : ℕ} (hu : u ≤ c) (E : ℝ) :
    update E (model loss newLoss c) u = update E loss u := by
  induction u with
  | zero => simp
  | succ u ih => rw [update_succ, update_succ, ih (by omega), model, ite_eq_left (show u < c from hu)]

theorem model_after (loss : ℕ → ℝ) {c : ℕ} {E : ℝ} (hs : s.energy = update E loss c)
    (b : Scale ι) (P Q : Parameter → Orbit ι) (n r : ℕ) :
    update E (model loss (forecastLoss b P Q s n) c) (c+r) =
      (trajectory b P Q s n r).energy := by
  induction r with
  | zero =>
    rw [Nat.add_zero, model_before _ _ le_rfl, trajectory_zero, hs]
  | succ r ih =>
    rw [← Nat.add_assoc, update_succ, ih, energy_step]
    simp only [model, ite_eq_right (not_lt.mpr (Nat.le_add_right c r)), Nat.add_sub_cancel_left]

end Kirchhoff.Unified.Forecast
