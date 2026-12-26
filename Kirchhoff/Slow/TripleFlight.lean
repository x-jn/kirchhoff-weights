module

public import Kirchhoff.Slow.FlightPlane
public import Kirchhoff.Certificate.FlightTails

@[expose] public section

/-!
# Physical realization of a two-sided lifted itinerary

At every section hit the lifted coordinates are reset by a sign change.
Duplicating just one of the two signs gives the correct orientation for
every three-mode flight regardless of which index is active. The clock
is additive in both directions. After removing the signs, all the arcs
belong to a single global orbit of the unforced physical system.
-/

noncomputable section

open Set Filter

namespace Kirchhoff.Slow.TripleFlight

open Itinerary (Node)
open Section (Side)
open PhysicalLift
open PlanarArc (index other)

/-- Physical mode whose sign must be copied at a hit. -/
def source (σ : Order) (s : Side) (k : Fin 3) : Fin 2 :=
  ![index s, index s, other (index s)] (σ k)

theorem signs_source (σ : Order) (s : Side) (i : Node) (k : Fin 3) :
    signs σ s i k = Certificate.Physical.signs i (source σ s k) := by
  cases s <;> simp only [signs, source] <;> generalize σ k = j <;> fin_cases j <;> rfl

def orientation (σ : Order) (s : Side) (l : ℤ → Node) (n : ℤ) : Fin 3 → ℝ :=
  Certificate.BilateralFlight.orientation l n ∘ source σ s

@[simp] theorem orientation_zero (σ : Order) (s : Side) (l : ℤ → Node) :
    orientation σ s l 0 = 1 := by
  funext k
  simp [orientation]

theorem orientation_succ (σ : Order) (s : Side) (l : ℤ → Node) (n : ℤ) :
    orientation σ s l (n + 1) = orientation σ s l n * signs σ s (l n) := by
  funext k
  simp only [orientation, Certificate.BilateralFlight.orientation_succ, Function.comp_apply,
    Pi.mul_apply, signs_source]

theorem orientation_sq (σ : Order) (s : Side) (l : ℤ → Node) (n : ℤ) (k : Fin 3) :
    orientation σ s l n k ^ 2 = 1 :=
  Certificate.BilateralFlight.orientation_sq l n (source σ s k)

/-- The origin of physical time occurs at hit zero. -/
def clock (τ : ℤ → ℝ) (n : ℤ) : ℝ :=
  (∑ i ∈ Finset.range n.toNat, τ i) -
  (∑ i ∈ Finset.range (-n).toNat, τ (-(i : ℤ) - 1))

@[simp] theorem clock_zero (τ : ℤ → ℝ) : clock τ 0 = 0 := by simp [clock]

theorem clock_succ (τ : ℤ → ℝ) (n : ℤ) : clock τ (n + 1) = clock τ n + τ n := by
  unfold clock
  by_cases hn : 0 ≤ n
  · rw [show (n + 1).toNat = n.toNat + 1 by omega, Finset.sum_range_succ,
        show (-(n + 1)).toNat = (-n).toNat by omega, show (n.toNat : ℤ) = n by omega]
    ring
  · rw [show (-n).toNat = (-(n + 1)).toNat + 1 by omega, Finset.sum_range_succ,
        show (n + 1).toNat = n.toNat by omega,
        show -((-(n + 1)).toNat : ℤ) - 1 = n by omega]
    ring

theorem strict_clock {τ : ℤ → ℝ} (hp : ∀ n, 0 < τ n) : StrictMono (clock τ) := by
  apply strictMono_int_of_lt_succ
  intro n
  rw [clock_succ]
  exact lt_add_of_pos_right _ (hp n)



section Clock

variable {τ : ℤ → ℝ} {d : ℝ}

theorem clock_gap (hd : ∀ i, d ≤ τ i) {m n : ℤ} (hmn : m ≤ n) :
    ((n : ℝ) - m) * d ≤ clock τ n - clock τ m := by
  have hm : Monotone (fun i : ℤ => clock τ i - (i : ℝ) * d) := by
    apply monotone_int_of_le_succ
    intro i
    rw [clock_succ, Int.cast_add, Int.cast_one]
    linarith only [hd i]
  linarith only [show clock τ m - (m : ℝ) * d ≤ clock τ n - (n : ℝ) * d from hm hmn]

theorem clock_atTop (hp : 0 < d) (hd : ∀ i, d ≤ τ i) : Tendsto (clock τ) atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨n, hn⟩ := exists_int_gt (t / d)
  filter_upwards [eventually_ge_atTop (max 0 n)] with m hm
  have hmn : (n : ℝ) ≤ m := by exact_mod_cast (le_max_right 0 n).trans hm
  have h := clock_gap hd ((le_max_left 0 n).trans hm)
  rw [clock_zero, Int.cast_zero, sub_zero, sub_zero] at h
  exact ((div_lt_iff₀ hp).mp (hn.trans_le hmn)).le.trans h

theorem clock_atBot (hp : 0 < d) (hd : ∀ i, d ≤ τ i) : Tendsto (clock τ) atBot atBot := by
  refine tendsto_atBot.2 fun t => ?_
  obtain ⟨n, hn⟩ := exists_int_lt (t / d)
  filter_upwards [eventually_le_atBot (min 0 n)] with m hm
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm.trans (min_le_right 0 n)
  have h := clock_gap hd (hm.trans (min_le_left 0 n))
  rw [clock_zero, Int.cast_zero, zero_sub, zero_sub, neg_mul, neg_le_neg_iff] at h
  exact h.trans ((lt_div_iff₀ hp).mp (hmn.trans_lt hn)).le

/-- A positive common separation of the hits rules out a finite
accumulation at either end. -/
theorem containing (hp : 0 < d) (hd : ∀ i, d ≤ τ i) (t : ℝ) :
    ∃! n : ℤ, clock τ n ≤ t ∧ t < clock τ (n + 1) := by
  have hs := strict_clock (fun i => hp.trans_le (hd i))
  obtain ⟨u, hu⟩ := ((clock_atTop hp hd).eventually (eventually_gt_atTop t)).exists
  obtain ⟨v, hv⟩ := ((clock_atBot hp hd).eventually (eventually_le_atBot t)).exists
  have hb : ∃ b, ∀ n, clock τ n ≤ t → n ≤ b :=
    ⟨u, fun _ hn => (hs.lt_iff_lt.mp (hn.trans_lt hu)).le⟩
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n => clock τ n ≤ t) hb ⟨v, hv⟩
  refine ⟨n, ⟨hn, lt_of_not_ge fun h => ?_⟩, ?_⟩
  · have := hmax (n + 1) h
    omega
  · rintro m ⟨hm, hm'⟩
    have := hmax m hm
    have := hs.lt_iff_lt.mp (hn.trans_lt hm')
    omega

end Clock

/-- Exact signed hit identities at every integer, with time measured
in the physical flow. -/
def Signed (σ : Order) (s : Side) (l : ℤ → Node) (β : ℝ) (f : Fin 3 → ℝ)
    (x : ℤ → Triple) (τ : ℤ → ℝ) : Prop :=
  ∀ n, Modal.flow β f (x n) (τ n) = Modal.reflectPairs (signs σ s (l n)) (x (n+1))

variable {σ : Order} {s : Side} {l : ℤ → Node} {β : ℝ} {f : Fin 3 → ℝ}
  {x : ℤ → Triple} {τ : ℤ → ℝ}

theorem Signed.continue_path (h : Signed σ s l β f x τ) (n : ℤ) (t : ℝ) :
    Modal.flow β f (x n) (τ n + t) =
      Modal.reflectPairs (signs σ s (l n)) (Modal.flow β f (x (n+1)) t) := by
  rw [Modal.flow_add, h n, Modal.flow_reflect (signs_sq _ _ _)]

theorem Signed.lift_path (h : Signed σ s l β f x τ) (n : ℤ) (t : ℝ) :
    Modal.flow β f (x 0) t = Modal.reflectPairs (orientation σ s l n)
      (Modal.flow β f (x n) (t - clock τ n)) := by
  let P := fun m => Modal.reflectPairs (orientation σ s l m)
    (Modal.flow β f (x m) (t - clock τ m))
  have hs (m : ℤ) : P (m + 1) = P m := by
    dsimp only [P]
    rw [orientation_succ, Modal.reflect_mul, clock_succ, ← h.continue_path,
      show τ m + (t - (clock τ m + τ m)) = t - clock τ m by ring]
  have hp : P n = P 0 := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ j ih => exact (hs _).trans ih
    | pred j ih =>
      have hu := hs (-(j : ℤ) - 1)
      rw [sub_add_cancel] at hu
      exact hu.symm.trans ih
  change _ = P n
  rw [hp]
  ext k <;> simp [P, Modal.reflectPairs]

theorem Signed.lift_hit (h : Signed σ s l β f x τ) (n : ℤ) :
    Modal.flow β f (x 0) (clock τ n) =
      Modal.reflectPairs (orientation σ s l n) (x n) := by
  rw [h.lift_path n, sub_self, Modal.flow_zero]

theorem Signed.doubled_period (h : Signed σ s l β f x τ) (hp : ∀ n, 0 < τ n)
    {k : ℤ} (hk : 0 < k) (hx : x k = x 0) :
    0 < 2 * clock τ k ∧ Function.Periodic (Modal.flow β f (x 0)) (2 * clock τ k) := by
  have hpos := strict_clock hp hk
  rw [clock_zero] at hpos
  have hit := h.lift_hit k
  rw [hx] at hit
  exact ⟨mul_pos (by norm_num) hpos, Modal.periodic_of_signed (orientation_sq _ _ _ _) hit⟩

end Kirchhoff.Slow.TripleFlight
