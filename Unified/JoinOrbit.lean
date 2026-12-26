module

public import Unified.JoinChain
public import Unified.JoinConcat
public import Unified.JoinTimes

@[expose] public section

/-! # Physical-time coordinates and energy on the glued path -/

noncomputable section
namespace Kirchhoff.Unified.Join.Chain
open Damping.Arcs Set Kirchhoff.Duration

variable {ι : Type*} {β E : ℝ} {ω δ : ι → ℝ} {n : ℕ} (C : Chain β ω δ n)

def cell (s : ℕ) := Icc (start C.step s) (start C.step (s+1))
def localTime (s : ℕ) := clock (start C.step s) (C.L s)

theorem next_time {s : ℕ} (hs : s < n) :
    start C.step (s+1) = start C.step s + C.D s / C.L s := by
  rw [start_succ, C.step_eq hs]

theorem localTime_mem {s : ℕ} (hs : s < n) {t : ℝ} (ht : t ∈ C.cell s) :
    C.localTime s t ∈ Icc 0 (C.D s) :=
  clock_maps (C.unit_pos _ hs) (C.next_time hs) ht

structure Motion where
  X : ι → ℝ → ℝ
  V : ι → ℝ → ℝ
  solves : IsArc C.I β ω δ X V (Icc 0 (start C.step n))
  reads : ∀ s < n, ∀ i ∈ C.I, ∀ t ∈ C.cell s,
    X i t = C.x s i (C.localTime s t) ∧ V i t = C.v s i (C.localTime s t)
  empty : n = 0 → ∀ i t, X i t = 0 ∧ V i t = 0

theorem has_motion : Nonempty C.Motion := by
  by_cases hn : n = 0
  · refine ⟨⟨fun _ _ => 0, fun _ _ => 0, ?_, fun s hs => by omega,
      fun _ _ _ => ⟨rfl,rfl⟩⟩⟩
    intro t _ i _
    simp only [mul_zero, sub_zero]
    exact ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩
  obtain ⟨X,V,h,h'⟩ := concatenate (b := start C.step) (start_mono C.step_nn)
    (Nat.pos_of_ne_zero hn) C.unit_pos (fun _ hs => C.next_time hs) C.solves C.next_x C.next_v
  rw [start_zero] at h
  exact ⟨⟨X,V,h,h',fun he => (hn he).elim⟩⟩

def motion : C.Motion := Classical.choice C.has_motion

variable {C} (M : C.Motion)

theorem Motion.energy_cell {s : ℕ} (hs : s < n) {t : ℝ} (ht : t ∈ C.cell s) :
    energy C.I β M.X M.V t = C.level s (C.localTime s t) := by
  have hx : mass C.I M.X t = mass C.I (C.x s) (C.localTime s t) :=
    Finset.sum_congr rfl fun i hi => congrArg (· ^ 2) (M.reads s hs i hi t ht).1
  have hv : mass C.I M.V t = mass C.I (C.v s) (C.localTime s t) :=
    Finset.sum_congr rfl fun i hi => congrArg (· ^ 2) (M.reads s hs i hi t ht).2
  rw [energy, hx, hv]
  rfl

theorem first_cell (C : Chain β ω δ n) : 0 ∈ C.cell 0 := by
  simpa [cell] using ((start_mono C.step_nn) (Nat.zero_le 1))

theorem Motion.initial_cell (hn : 0 < n) {i : ι} (hi : i ∈ C.I) :
    M.X i 0 = C.x 0 i 0 ∧ M.V i 0 = C.v 0 i 0 := by
  simpa only [localTime, start_zero, clock_left] using M.reads 0 hn i hi 0 C.first_cell

theorem Motion.initial_energy (hn : 0 < n) :
    energy C.I β M.X M.V 0 = C.level 0 0 := by
  simpa only [localTime, start_zero, clock_left] using M.energy_cell hn C.first_cell

theorem Motion.no_steps (hn : n = 0) (t : ℝ) :
    energy C.I β M.X M.V t = 0 := by
  simp [energy, mass, potential, fun i => (M.empty hn i t).1,
    fun i => (M.empty hn i t).2]

theorem Motion.bounds (hn : 0 < n) (hd : ∀ i ∈ C.I, 0 ≤ δ i)
    (h0 : C.level 0 0 = E) (hcost : start C.paid n ≤ E/4)
    {t : ℝ} (ht : t ∈ Icc 0 (start C.step n)) :
    energy C.I β M.X M.V t ∈ Icc (3*E/4) E := by
  obtain ⟨s,hs,ht'⟩ := covers (b := start C.step) hn (by simpa using ht)
  rw [M.energy_cell hs ht']
  exact C.bounds hd h0 hcost hs (C.localTime_mem hs ht')

end Kirchhoff.Unified.Join.Chain
