module

public import Unified.StageDamping
public import Unified.StageZeta
public import Unified.StageZetaCost

@[expose] public section

/-!
# Physical past estimates of Lemma 5

The band is [s,t], with introduction at t. The same normalized
solution is used before and inside the band, including the empty band.
The stronger estimate at node zero uses the full divisor condition,
which is absent for the exceptional label F₁.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions Weights.Phase Damping.Waits Real Finset

def pastFactor (α σ : ℝ) (s j : ℕ) := if s ≤ j then (2:ℝ) else exp (α/64*σ)

theorem pastFactor_pos (α σ : ℝ) (s j : ℕ) : 0 < pastFactor α σ s j := by
  unfold pastFactor
  split <;> positivity

/-- Bounds on a single path, in the orientation of its past band. -/
structure PastData (T : ℕ → Op) (D G : ℕ → ℝ) (v : Plane)
    (s t : ℕ) (A B c d μ α L : ℝ) : Prop where
  det : ∀ i, (T i).det = 1
  dur : ∀ i < t, D i ≤ d
  growth : ∀ i, 1 ≤ G i
  band : ScaledBound (shift T s) G (t-s) B
  pull : Pull (shift T s) G (t-s) v c
  far : ProductBound T 0 s (A * exp (α/64*L))
  expansion : 0 < s → exp (2*μ*L) ≤ divisor G 0 (t-s)

variable {T U : ℕ → Op} {g h D D' Δ : ℕ → ℝ} {v : Plane} {s t j l K W : ℕ}
  {a R α β μ γ d A B c C : ℝ} {V S H : ℕ → ℝ} {p : ℕ → ℕ}

/-- A shared schedule and the damping value of one passive label. -/
structure LabelClock (a R α β γ : ℝ) (V S H : ℕ → ℝ) (p : ℕ → ℕ)
    (K W l : ℕ) (d : ℝ) : Prop where
  ready : DampingReady a R α V S H K W d
  allowed : Allowed S H W p
  small : β ≤ 1
  nonneg : 0 ≤ γ
  growth : 1 + γ ≤ V l

namespace LabelClock

theorem past_scalar (r : LabelClock a R α β γ V S H p K W l d)
    (hband : ∀ i ∈ Ico s t, l ≤ nodeGen S H p i + K + 1)
    (hd : ∀ i < t, D i ≤ d) (hj : j ≤ t) :
    multiplier (exponent a R β γ S H p D) t j ≤ pastFactor α (S l) s j := by
  have hD (i) (hi : i ∈ Ico j t) := hd i (mem_Ico.mp hi).2
  rw [past_multiplier _ hj,pastFactor]
  split
  next h =>
    exact r.ready.band r.allowed r.small r.nonneg r.growth hD
      (fun i hi => hband i (mem_Ico.mpr
        ⟨h.trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩))
  exact exp_le_exp.mpr (r.ready.full r.allowed r.small r.nonneg r.growth hD)

theorem past_change (r : LabelClock a R α β γ V S H p K W l d)
    (hD : ∀ i < t, |D i - D' i| ≤ C * Δ i) (hC : 0 ≤ C) (hΔ : ∀ i, 0 ≤ Δ i) (j : ℕ) :
    ∑ i ∈ Ico j t, |exponent a R β γ S H p D i - exponent a R β γ S H p D' i| ≤
      C * freq R a l * ∑ k ∈ range t, Δ k := by
  refine (r.ready.exponent_change_sum r.small r.nonneg r.growth
    (fun i hi => hD i (mem_Ico.mp hi).2) p).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hC (freq_pos r.ready.rpos r.ready.apos l).le))
  calc
    _ ≤ ∑ i ∈ Ico j t, Δ i :=
      sum_le_sum fun i _ => mul_le_of_le_one_left (hΔ i)
        ((r.ready.err_le _).trans r.ready.small)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun i _ _ => hΔ i)

end LabelClock

namespace PastData

theorem size (ht : PastData T D g v s t A B c d μ α (H (l-1)))
    (r : LabelClock a R α β γ V S H p K W l d) (u : Scale A B c C (freq R a l))
    (hμ : 0 < μ) (hα : α = μ/4) (hσ : S l ≤ 2*H (l-1)) (hj : j ≤ t) :
    pastFactor α (S l) s j * ‖pastValue T s t v j‖ ≤ pastCap A B c := by
  have ha := r.ready.alpha
  have hh := r.ready.Hnonneg (l-1)
  refine past_scaled_norm ht.growth u.band u.expansion ht.band ht.pull
    (pastFactor_pos ..).le hj ?_ (fun h => (ht.far.interval (Nat.zero_le j)
      le_rfl).travel_le h.le) (exp_pos _) (fun h => ht.expansion ((Nat.zero_le j).trans_lt h)) ?_
  · intro h
    rw [pastFactor,ite_eq_left h,pastCap]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (div_nonneg u.band.le u.expansion.le)
  · intro h
    rw [pastFactor,ite_eq_right h.not_ge]
    exact (u.far (exp_pos _) (one_le_exp_iff.mpr (by positivity))
      (exp_pos _) (past_reserve hμ hα hh hσ)).2.2

theorem bound (ht : PastData T D g v s t A B c d μ α (H (l-1)))
    (r : LabelClock a R α β γ V S H p K W l d) (u : Scale A B c C (freq R a l))
    (hμ : 0 < μ) (hα : α = μ/4) (hσ : S l ≤ 2*H (l-1))
    (hband : ∀ i ∈ Ico s t, l ≤ nodeGen S H p i + K + 1) (hst : s ≤ t) (hj : j ≤ t) :
    ‖zeta T (exponent a R β γ S H p D) t (travel T s t) v j‖ ≤ pastCap A B c := by
  rw [zeta_past ht.det _ _ hst hj,norm_smul,Real.norm_of_nonneg (multiplier_pos ..).le]
  exact (mul_le_mul_of_nonneg_right (r.past_scalar hband ht.dur hj) (norm_nonneg _)).trans
    (ht.size r u hμ hα hσ hj)

theorem initial (ht : PastData T D g v s t A B c d μ α (H (l-1)))
    (r : LabelClock a R α β γ V S H p K W l d) (u : Scale A B c C (freq R a l))
    (hμ : 0 < μ) (hα : α = μ/4) (hσ : S l ≤ 2*H (l-1))
    (hconst : A*(B/c) ≤ exp (μ/2*S 0))
    (hexp : exp (2*μ*H (l-1)) ≤ divisor g 0 (t-s)) (hst : s ≤ t) (hj : j ≤ s) :
    ‖zeta T (exponent a R β γ S H p D) t (travel T s t) v j‖ ≤ exp (-μ*H (l-1)) := by
  have hN := r.ready.full r.allowed r.small r.nonneg r.growth
    (F := Ico j t) (D := D) (fun i hi => ht.dur i (mem_Ico.mp hi).2)
  rw [zeta_past ht.det _ _ hst (hj.trans hst),norm_smul,Real.norm_of_nonneg
    (multiplier_pos ..).le,past_multiplier _ (hj.trans hst)]
  have hh := r.ready.Hnonneg (l-1)
  have hS := (r.ready.Smono (Nat.zero_le (l-1))).trans (r.ready.upper _)
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hN) (norm_nonneg _)).trans
    ((past_far_norm ht.growth u.band u.expansion ht.band ht.pull (exp_pos _).le hj
      ((ht.far.interval (Nat.zero_le j) le_rfl).travel_le hj) (exp_pos _) hexp).trans
      (past_far_reserve hμ hα hh hσ (hconst.trans (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hS (by positivity))))))

theorem stability (ht : PastData T D g v s t A B c d μ α (H (l-1)))
    (hu : PastData U D' h v s t A B c d μ α (H (l-1)))
    (r : LabelClock a R α β γ V S H p K W l d) (u : Scale A B c C (freq R a l))
    (hμ : 0 < μ) (hα : α = μ/4) (hσ : S l ≤ 2*H (l-1)) (hv : ‖v‖ = 1)
    (hband : ∀ i ∈ Ico s t, l ≤ nodeGen S H p i + K + 1) (hst : s ≤ t)
    (hΔ : ∀ i, 0 ≤ Δ i) (hD : ∀ i < t, |D i - D' i| ≤ C * Δ i)
    (hnear : ∀ i, s ≤ i → i < t → ‖T i - U i‖ ≤ C * Δ i)
    (hfar : ∀ i < s, ‖T i - U i‖ ≤ C * freq R a l * Δ i)
    (hj : j ≤ t) :
    ‖zeta T (exponent a R β γ S H p D) t (travel T s t) v j -
     zeta U (exponent a R β γ S H p D') t (travel U s t) v j‖ ≤
      freq R a l ^ 2 * ∑ i ∈ range t, Δ i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u.past_budget
    (sum_nonneg fun i _ => hΔ i))
  refine physical_past_difference ht.det hu.det hst hj (r.past_scalar hband ht.dur hj)
    (r.past_scalar hband hu.dur hj) (hu.size r u hμ hα hσ hj) ?_
    (r.past_change hD u.rate hΔ j)
  have hA := zero_le_one.trans u.product
  have ha := r.ready.alpha
  have hh := r.ready.Hnonneg (l-1)
  have ho := u.far (exp_pos _) (one_le_exp_iff.mpr (by positivity))
    (exp_pos _) (past_reserve hμ hα hh hσ)
  refine past_scaled_difference hv hst ht.growth hu.growth u.band u.expansion ht.band hu.band
    ht.pull hu.pull hΔ hnear hfar (mul_nonneg hA (exp_pos _).le) ht.far hu.far
    (exp_pos _) ht.expansion hu.expansion (by positivity) (pastFactor_pos ..) hj ?_ ?_ ?_
  · intro h
    rw [pastFactor,ite_eq_left h]
    exact u.near le_rfl
  · intro h
    rw [pastFactor,ite_eq_right h.not_ge]
    exact ho.1
  · intro h
    rw [pastFactor,ite_eq_right h.not_ge]
    exact ho.2.1

end PastData
end Kirchhoff.Unified.Stage.Passive
