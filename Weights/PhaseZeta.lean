module

public import Weights.PhaseScale
public import Weights.PhaseGrowth

@[expose] public section

/-!
# Normalized passive solutions on chronological nodes

In a past band [s,t] the outer end is s. In a future band it is t.
The prescribed direction at the other end is fixed. The formulas at
the outer ends agree with the far propagation, including zero-length
bands. Derivatives and amplitudes use the same two physical coordinates.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade.Directions Cascade.Products Finset
open scoped RealInnerProductSpace InnerProduct

variable {T U : ℕ → Op} {g h : ℕ → ℝ} {e : Plane} {s t j L l : ℕ}
    {B c C μ α : ℝ} {S H : ℕ → ℝ}

def pastValue (T : ℕ → Op) (s t : ℕ) (e : Plane) (j : ℕ) :=
  if j < s then adjugate (travel T j s) (prepared (shift T s) (t-s) e 0)
  else prepared (shift T s) (t-s) e (j-s)

def futureValue (T : ℕ → Op) (s t : ℕ) (e : Plane) (j : ℕ) :=
  if j ≤ t then prepared (reverseOp T t) (t-s) e (t-j)
  else travel T t j (prepared (reverseOp T t) (t-s) e 0)

theorem past_inside (hj : s ≤ j) :
    pastValue T s t e j = prepared (shift T s) (t-s) e (j-s) := by
  rw [pastValue,ite_eq_right hj.not_gt]

theorem past_outside (hj : j ≤ s) :
    pastValue T s t e j = adjugate (travel T j s) (prepared (shift T s) (t-s) e 0) := by
  rcases hj.eq_or_lt with rfl|h
  · rw [past_inside le_rfl,Nat.sub_self,travel_self,adjugate_one]
    rfl
  rw [pastValue,ite_eq_left h]

theorem future_inside (hj : j ≤ t) :
    futureValue T s t e j = prepared (reverseOp T t) (t-s) e (t-j) := by
  rw [futureValue,ite_eq_left hj]

theorem future_outside (hj : t ≤ j) :
    futureValue T s t e j = travel T t j (prepared (reverseOp T t) (t-s) e 0) := by
  rcases hj.eq_or_lt with rfl|h
  · rw [future_inside le_rfl,Nat.sub_self,travel_self]
    rfl
  rw [futureValue,ite_eq_right h.not_ge]

theorem past_step (hd : (T j).det = 1) (s t : ℕ) (e : Plane) :
    pastValue T s t e (j+1) = T j (pastValue T s t e j) := by
  by_cases hj : j < s
  · rw [past_outside hj.le,past_outside (Nat.succ_le_of_lt hj),
      travel_split T (Nat.le_succ j) (Nat.succ_le_of_lt hj),travel_one,adjugate_prod,
      ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,apply_inv hd]
  · rw [past_inside (by omega : s ≤ j+1),past_inside (by omega : s ≤ j),
      show j+1-s = j-s+1 by omega,prepared_step,shift,Nat.add_sub_of_le (by omega : s ≤ j)]

theorem future_step (hd : (T j).det = 1) (s t : ℕ) (e : Plane) :
    futureValue T s t e (j+1) = T j (futureValue T s t e j) := by
  by_cases hj : j < t
  · rw [future_inside hj.le,future_inside (Nat.succ_le_of_lt hj),
      show t-j = t-(j+1)+1 by omega,prepared_step,reverseOp,mirror,
      show t-(t-(j+1)+1) = j by omega,apply_inv hd]
  · rw [future_outside (by omega : t ≤ j+1),future_outside (by omega : t ≤ j),
      travel_split T (by omega : t ≤ j) (Nat.le_succ j),travel_one]
    rfl

theorem past_normed (hd : ∀ j, (T j).det = 1) (he : ‖e‖ = 1) (hst : s ≤ t) :
    ⟪e, pastValue T s t e t⟫ = 1 := by
  rw [past_inside hst]
  exact prepared_normed (fun _ => hd _) he _

theorem future_normed (hd : ∀ j, (T j).det = 1) (he : ‖e‖ = 1) (hst : s ≤ t) :
    ⟪e, futureValue T s t e s⟫ = 1 := by
  rw [future_inside hst]
  exact prepared_normed (fun _ => (det_adjugate _).trans (hd _)) he _

theorem prepared_uniform {N k : ℕ} (hg : ∀ j, 1 ≤ g j)
    (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound T g N B) (hp : Pull T g N e c) (hk : k ≤ N) :
    ‖prepared T N e k‖ ≤ B/c :=
  (prepared_bound hg hc hb hp hk).trans (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (divisor_prefix hg).1))

/-- Exponential smallness at and before the outer end. -/
theorem past_far (hs₀ : 0 ≤ S 0) (hl : S 0 ≤ H l) (hμ : 0 ≤ μ) (hα : α/64 ≤ μ/2)
    (hR : C * (B/c) ≤ Real.exp (μ/2 * S 0))
    (hg : ∀ j, 1 ≤ g j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound (shift T s) g (t-s) B) (hp : Pull (shift T s) g (t-s) e c)
    (hD : Real.exp (2*μ*H l) ≤ divisor g 0 (t-s))
    (hO : ‖travel T j s‖ ≤ C * Real.exp (α/64 * H l)) (hj : j ≤ s) :
    ‖pastValue T s t e j‖ ≤ Real.exp (-μ * H l) := by
  rw [past_outside hj]
  exact zeta_far hs₀ hl hμ hα hR hO (prepared_outer hg hB hc hb hp hD)

/-- Uniform bound including an arbitrary truncation at t. -/
theorem future_bound (hs₀ : 0 ≤ S 0) (hl : S 0 ≤ S l) (hα : 0 ≤ α)
    (hR : B/c ≤ Real.exp (α/16 * S 0))
    (hg : ∀ j, 1 ≤ g j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound (reverseOp T t) g (t-s) B)
    (hp : Pull (reverseOp T t) g (t-s) e c)
    (hO : t < j → ‖travel T t j‖ ≤ Real.exp (α/16 * S l)) (hj : s ≤ j) :
    ‖futureValue T s t e j‖ ≤ (√(cutoff α S l))⁻¹ := by
  rcases le_or_gt j t with h|h
  · rw [future_inside h]
    have h₀ : ‖(1 : Op)‖ ≤ Real.exp (α/16 * S l) := by
      rw [norm_one,Real.one_le_exp_iff]
      have := hs₀.trans hl
      positivity
    exact zeta_future (O := 1) (x := prepared (reverseOp T t) (t-s) e (t-j))
      hl hα hR h₀ (prepared_uniform hg hB hc hb hp (by omega : t-j ≤ t-s))
  · rw [future_outside h.le]
    exact zeta_future hl hα hR (hO h) (prepared_uniform hg hB hc hb hp (Nat.zero_le _))

/-- The full past conclusion, with the initial exception stated on the
exponential estimate alone. For F₁ the uniform estimate still applies. -/
theorem past_bound {K : ℕ} {i : Cascade.Label} {extra : ℕ → ℕ}
    (hs₀ : 0 ≤ S 0) (hl : S 0 ≤ H (i.1-1)) (hμ : 0 ≤ μ) (hα₀ : 0 ≤ α) (hα : α/64 ≤ μ/2)
    (hK : 2 ≤ K) (hi : 1 ≤ i.1)
    (hR : C * (B/c) ≤ Real.exp (μ/2 * S 0)) (hC : 1 ≤ C)
    (hg : ∀ j, 1 ≤ g j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound (shift T (pastStart S H extra K i)) g
      (pastLength S H extra K i) B)
    (hp : Pull (shift T (pastStart S H extra K i)) g
      (pastLength S H extra K i) e c)
    (hs : i ≠ (1,Cascade.Letter.F) → ∀ j < pastLength S H extra K i,
      inStay S H extra (4*i.1-4) (pastStart S H extra K i + j) → Real.exp (2*μ) ≤ g j)
    (hO : ∀ j < pastStart S H extra K i, ‖travel T j (pastStart S H extra K i)‖ ≤
      C * Real.exp (α/64 * H (i.1-1))) :
    let s := pastStart S H extra K i
    let t := pastStop S H extra i
    (∀ j ≤ t, ‖pastValue T s t e j‖ ≤ max (B/c) 1) ∧
    (i ≠ (1,Cascade.Letter.F) → ∀ j ≤ s, ‖pastValue T s t e j‖ ≤ Real.exp (-μ*H (i.1-1))) := by
  let s := pastStart S H extra K i
  let t := pastStop S H extra i
  have hL := hs₀.trans hl
  have hfar (hne : i ≠ (1,Cascade.Letter.F)) (j : ℕ) (hj : j ≤ s) :
      ‖pastValue T s t e j‖ ≤ Real.exp (-μ*H (i.1-1)) := by
    refine past_far hs₀ hl hμ hα hR hg hB hc hb hp
      (past_growth hμ hK hi hne hg (hs hne)) ?_ hj
    rcases hj.eq_or_lt with rfl|h
    · rw [travel_self,norm_one]
      exact one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp_iff.mpr (by positivity))
    exact hO _ h
  refine ⟨?_,hfar⟩
  intro j hj
  change ‖pastValue T s t e j‖ ≤ _
  rcases le_or_gt s j with h|h
  · rw [past_inside h]
    exact (prepared_uniform hg hB hc hb hp (Nat.sub_le_sub_right hj s)).trans (le_max_left ..)
  · have hne : i ≠ (1,Cascade.Letter.F) := by
      rintro rfl
      have heq : s = 0 := by
        unfold s pastStart
        simp [Nat.sub_eq_zero_of_le (show 1 ≤ K by omega)]
      omega
    exact (hfar hne _ h.le).trans ((Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) hL)).trans (le_max_right ..))

end Kirchhoff.Weights.Phase
