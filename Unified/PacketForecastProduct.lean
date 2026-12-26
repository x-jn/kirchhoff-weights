module

public import Unified.PacketForecastSigned
public import Unified.ForecastPath

@[expose] public section

/-!
# Every old frequency across both marks

The shear on a fixed spectral fibre is constant in time. We
compare forms at successive parameters separately on the two
sides, and use the target period at the flight. The estimate
also controls subproducts and their inverses.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Cascade.Products
open Cascade.PassiveTransfer (Op Pair)
open Weights.Old Weights.Old.Period
open Damping.Transfer Finset


variable {M L ρ k r : ℝ} {P Q : Parameter → Period} {K : Set Parameter}
    {q : ℕ → Parameter} {s t : ℕ}

/-- Throughout the closed spectral ball only the absolute drag
is required to be small. -/
theorem product (hM : Real.exp 1 ≤ M) (hL : 0 ≤ L)
    (hρ : Slow (2*M) ρ) (hk : k^2 ≤ (2*M)⁻¹)
    (hd : |ρ*k| ≤ r) (hn : (t:ℝ)*(r*M) ≤ 1)
    (hP : Periods P K M L) (hQ : Periods Q K M L)
    (hq : ∀ u ≤ t, q u ∈ K) (hv : L * variation q t ≤ 1)
    (hst : s ≤ t) (f : ℕ) :
    Controlled (price M)
      (segment (fun u => advance ρ k (orbitAt P Q q f u)) s (t-s)) := by
  let A := orbitAt P Q q f
  let e := fun u => L * ‖q (u+1)-q u‖
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm₀ := zero_le_one.trans hm
  have ha (u : ℕ) (_ : s ≤ u) (hu : u < t) : Valid M (A u) := by
    unfold A orbitAt
    split
    · exact hP.valid _ (hq u hu.le)
    · exact hQ.valid _ (hq u hu.le)
  have he (u : ℕ) : 0 ≤ e u := mul_nonneg hL (norm_nonneg _)
  have hs : ∑ u ∈ range (t-0), e (0+u) ≤ 1 := by
    simpa only [Nat.sub_zero, Nat.zero_add, e, variation, mul_sum] using hv
  have hs' := (half_error (fun u _ _ => he u) hs (Nat.zero_le s) hst).2
  have hl (u : ℕ) (_ : s ≤ u) (_ : u < t) (hu : u < f) :
      Close (A u) (P (q u)) (M*(1/2:ℝ)^(f-u) + e u) := by
    have h := he u
    unfold A orbitAt
    rw [ite_eq_left hu]
    constructor
    · rw [sub_self, abs_zero]; positivity
    · intro v _; rw [sub_self, abs_zero]; positivity
  have hr (u : ℕ) (_ : s ≤ u) (_ : u < t) (hu : f < u) :
      Close (A u) (Q (q u)) (M*(1/2:ℝ)^(u-1-f) + e u) := by
    have h := he u
    unfold A orbitAt
    rw [ite_eq_right (not_lt.mpr hu.le)]
    constructor
    · rw [sub_self, abs_zero]; positivity
    · intro v _; rw [sub_self, abs_zero]; positivity
  have hc := single_reduced (A := A) (P := fun u => P (q u)) (Q := fun u => Q (q u))
    (f := f) (r := 1/2) hM hρ hk (by norm_num) (by norm_num) hst ha
    (fun u _ hu => hP.valid _ (hq u (hu.trans (clip_between hst f).2)))
    (fun u _ hu => hQ.valid _ (hq u hu))
    (fun u _ _ => he u) hs' hl hr
    (fun u _ hu _ => hP.move _ (hq _ hu) _ (hq _ hu.le))
    (fun u _ hu _ => hQ.move _ (hq _ hu) _ (hq _ hu.le))
  exact signed_restore (T := fun u => reduced k (A u) ρ) hst (cost_bound hm hd ha hn) hc

theorem as_segment {T : ℕ → Op} {z : ℕ → Pair} {t : ℕ}
    (h : ∀ u < t, z (u+1) = T u (z u)) :
    z t = segment T 0 t (z 0) := by
  induction t with
  | zero => rw [segment_zero]; rfl
  | succ t ih =>
    rw [h t (Nat.lt_succ_self t), segment_succ, Nat.zero_add,
      ih (fun u hu => h u (Nat.lt_succ_of_lt hu))]
    rfl

end Kirchhoff.Unified.Forecast.Packet
