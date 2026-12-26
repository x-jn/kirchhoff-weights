module

public import Damping.Arcs
public import Kirchhoff.Analysis.Duration

@[expose] public section

/-! # Exact energy accounting on a finite arc sequence -/

noncomputable section
namespace Kirchhoff.Unified.Join
open Damping.Arcs Set Kirchhoff.Duration

variable {ι : Type*}

structure Chain (β : ℝ) (ω δ : ι → ℝ) (n : ℕ) where
  I : Finset ι
  x : ℕ → ι → ℝ → ℝ
  v : ℕ → ι → ℝ → ℝ
  D : ℕ → ℝ
  L : ℕ → ℝ
  unit_pos : ∀ s < n, 0 < L s
  time_pos : ∀ s < n, 0 < D s
  solves : ∀ s < n, IsArc I β (fun i => ω i / L s) (fun i => δ i / L s)
    (x s) (v s) (Icc 0 (D s))
  next_x : ∀ s, s+1 < n → ∀ i ∈ I, x s i (D s) = x (s+1) i 0
  next_v : ∀ s, s+1 < n → ∀ i ∈ I, v s i (D s) = v (s+1) i 0

namespace Chain
variable {β E : ℝ} {ω δ : ι → ℝ} {n : ℕ} (C : Chain β ω δ n)

def step (s : ℕ) := if s < n then C.D s / C.L s else 0
def paid (s : ℕ) := loss C.I (fun i => δ i / C.L s) (C.v s) 0 (C.D s)
def level (s : ℕ) := energy C.I β (C.x s) (C.v s)

theorem step_eq {s : ℕ} (hs : s < n) : C.step s = C.D s / C.L s :=
  ite_eq_left hs

theorem step_nn (s : ℕ) : 0 ≤ C.step s := by
  by_cases h : s < n
  · rw [C.step_eq h]
    exact div_nonneg (C.time_pos s h).le (C.unit_pos s h).le
  · simp [step, h]

theorem balance {s : ℕ} (hs : s < n) :
    C.level s (C.D s) + C.paid s = C.level s 0 :=
  (C.solves s hs).energy_balance (C.time_pos s hs).le

theorem transfer {s : ℕ} (hs : s+1 < n) :
    C.level s (C.D s) = C.level (s+1) 0 := by
  have hm (f : ℕ → ι → ℝ → ℝ)
      (h : ∀ i ∈ C.I, f s i (C.D s) = f (s+1) i 0) :
      mass C.I (f s) (C.D s) = mass C.I (f (s+1)) 0 :=
    Finset.sum_congr rfl fun i hi => congrArg (· ^ 2) (h i hi)
  unfold level energy
  rw [hm C.v (C.next_v s hs), hm C.x (C.next_x s hs)]

theorem account {s : ℕ} (hs : s < n) :
    C.level s 0 + start C.paid s = C.level 0 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [start_succ, ← C.transfer hs]
    have hs' : s < n := by omega
    linarith [C.balance hs', ih hs']

theorem paid_nn (hd : ∀ i ∈ C.I, 0 ≤ δ i) {s : ℕ} (hs : s < n) :
    0 ≤ C.paid s :=
  (C.solves s hs).loss_nonneg (C.time_pos s hs).le (fun i hi =>
    div_nonneg (hd i hi) (C.unit_pos s hs).le)

theorem bounds (hd : ∀ i ∈ C.I, 0 ≤ δ i)
    (h0 : C.level 0 0 = E) (hcost : start C.paid n ≤ E/4)
    {s : ℕ} (hs : s < n) {u : ℝ} (hu : u ∈ Icc 0 (C.D s)) :
    C.level s u ∈ Icc (3 * E / 4) E := by
  have hb := (C.solves s hs).energy_antitoneOn ordConnected_Icc
    (fun i hi => div_nonneg (hd i hi) (C.unit_pos s hs).le)
  have hmin : C.level s (C.D s) ≤ C.level s u :=
    hb hu (right_mem_Icc.mpr (C.time_pos s hs).le) hu.2
  have hmax : C.level s u ≤ C.level s 0 :=
    hb (left_mem_Icc.mpr (C.time_pos s hs).le) hu hu.1
  have hp : start C.paid (s+1) ≤ start C.paid n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs)
      (fun _ hm _ => C.paid_nn hd (Finset.mem_range.mp hm))
  have hz : 0 ≤ start C.paid s := Finset.sum_nonneg fun _ hm =>
    C.paid_nn hd ((Finset.mem_range.mp hm).trans hs)
  rw [start_succ] at hp
  constructor <;> linarith [C.account hs, C.balance hs]

end Chain
end Kirchhoff.Unified.Join
