module

public import Unified.StageZetaPast

@[expose] public section

/-!
# Normalized damped solution in a possibly truncated future band
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions Weights.Phase Real Finset
open Damping.Waits (freq freq_pos)

structure FutureData (T : ℕ → Op) (D G : ℕ → ℝ) (v : Plane)
    (s t m : ℕ) (B c α L : ℝ) : Prop where
  det : ∀ i, (T i).det = 1
  dur : ∀ i ∈ Ico s m, 0 ≤ D i
  growth : ∀ i, 1 ≤ G i
  band : ScaledBound (reverseOp T t) G (t-s) B
  pull : Pull (reverseOp T t) G (t-s) v c
  far : ProductBound T t m (exp (α/16*L))

variable {T U : ℕ → Op} {g h D D' Δ : ℕ → ℝ} {v : Plane} {s t j m l K W : ℕ}
  {a R α β γ d A B c C : ℝ} {V S H : ℕ → ℝ} {p : ℕ → ℕ}

namespace FutureData

theorem nonneg (ht : FutureData T D g v s t m B c α (S l))
    (r : LabelClock a R α β γ V S H p K W l d) (hm : j ≤ m) :
    ∀ i ∈ Ico s j, 0 ≤ exponent a R β γ S H p D i :=
  fun i hi => r.ready.exponent_nonneg r.nonneg β p (ht.dur i
    (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le hm⟩))

theorem reduced_size (ht : FutureData T D g v s t m B c α (S l))
    (r : LabelClock a R α β γ V S H p K W l d) (u : Scale A B c C (freq R a l))
    (hconst : B/c ≤ exp (α/16*S 0)) (hj : s ≤ j) (hm : j ≤ m) :
    ‖futureValue T s t v j‖ ≤ (√(Damping.Waits.cutoff α S l))⁻¹ :=
  future_bound (zero_le_one.trans (r.ready.Sle 0)) (r.ready.Smono (Nat.zero_le l))
    r.ready.alpha.le hconst ht.growth u.band u.expansion ht.band ht.pull
    (fun h => (ht.far.interval le_rfl hm).travel_le h.le) hj

theorem bound (ht : FutureData T D g v s t m B c α (S l))
    (r : LabelClock a R α β γ V S H p K W l d) (u : Scale A B c C (freq R a l))
    (hconst : B/c ≤ exp (α/16*S 0)) (hst : s ≤ t) (hj : s ≤ j) (hm : j ≤ m) :
    ‖zeta T (exponent a R β γ S H p D) s (adjugate (travel T s t)) v j‖ ≤
      (√(Damping.Waits.cutoff α S l))⁻¹ :=
  physical_future_bound ht.det hst hj (ht.nonneg r hm) (ht.reduced_size r u hconst hj hm)

theorem stability (ht : FutureData T D g v s t m B c α (S l))
    (hu : FutureData U D' h v s t m B c α (S l))
    (r : LabelClock a R α β γ V S H p K W l d) (u : Scale A B c C (freq R a l))
    (hconst : B/c ≤ exp (α/16*S 0)) (hv : ‖v‖ = 1)
    (hΔ : ∀ i, 0 ≤ Δ i) (hD : ∀ i ∈ Ico s m, |D i - D' i| ≤ C * Δ i)
    (hnear : ∀ i, s ≤ i → i < t → ‖T i - U i‖ ≤ C * Δ i)
    (hfar : ∀ i, t ≤ i → i < m → ‖T i - U i‖ ≤
      C * freq R a l * (radius a R V S H p i * Δ i))
    (hst : s ≤ t) (hj : s ≤ j) (hm : j ≤ m) :
    ‖zeta T (exponent a R β γ S H p D) s (adjugate (travel T s t)) v j -
     zeta U (exponent a R β γ S H p D') s (adjugate (travel U s t)) v j‖ ≤
      freq R a l ^ 2 * (Damping.Waits.cutoff α S l)⁻¹ *
        ((∑ i ∈ Ico s t, Δ i) + ∑ i ∈ Ico s j, radius a R V S H p i * Δ i) := by
  have hW (i) := mul_nonneg (r.ready.radius_pos p i).le (hΔ i)
  have hS := zero_le_one.trans (r.ready.Sle l)
  have hsc := u.future_budget (future_allowance r.ready.alpha.le hS).1
  rw [Real.sqrt_inv] at hsc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsc (add_nonneg
    (sum_nonneg fun i _ => hΔ i) (sum_nonneg fun i _ => hW i)))
  refine physical_future_difference ht.det hu.det hst hj (ht.nonneg r hm)
    (hu.nonneg r hm) (hu.reduced_size r u hconst hj hm) ?_ hΔ
    (mul_nonneg u.rate u.pos.le) (r.ready.exponent_change_sum r.small r.nonneg r.growth
      (fun i hi => hD i (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le hm⟩)) p)
  refine future_stability_scaled hv hst ht.growth hu.growth u.band u.expansion ht.band hu.band
    ht.pull hu.pull hΔ hW u.rate hnear ?_ r.ready.alpha.le hS ht.far hu.far
    u.large u.first_future u.second_future j hj hm
  intro i hi hi'
  exact (hfar i hi hi').trans_eq (by ring)

end FutureData
end Kirchhoff.Unified.Stage.Passive
