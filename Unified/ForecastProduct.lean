module

public import Damping.TransferEdge

@[expose] public section

/-!
# A physical product through the change of mark

The ideal periods on the two sides of the cut can be different. The
cut update already uses the target period. We apply the elliptic form
comparison after the constant shear by k, which translates the entire
coefficient by −k². The two endpoint shears therefore cost a single
constant. We restore every physical damping factor afterwards.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade.Products
open Cascade.PassiveTransfer (Op Pair)
open Weights.Old Weights.Old.Period
open Damping.Transfer Finset

def multiplier (M : ℝ) : ℝ := 4 * edgeConst (2*M) (1/2)

theorem multiplier_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ multiplier M := by
  unfold multiplier edgeConst halfConst flightConst
  positivity

/-- The exact physical one-period map (ρ is a relative frequency,
k is damping divided by frequency). -/
def advance (ρ k : ℝ) (p : Period) : Op :=
  Real.exp (-(ρ * k * p.duration)) • reduced k p ρ

def orbitAt {X : Type*} (P Q : X → Period) (q : ℕ → X) (f u : ℕ) : Period :=
  if u < f then P (q u) else Q (q u)

@[simp] theorem flight_period {X : Type*} (P Q : X → Period) (q : ℕ → X) (f : ℕ) :
    orbitAt P Q q f f = Q (q f) := ite_eq_right (Nat.lt_irrefl f)

private theorem to_segment {T : ℕ → Op} {z : ℕ → Pair} {t : ℕ}
    (h : ∀ u < t, z (u+1) = T u (z u)) :
    z t = segment T 0 t (z 0) := by
  induction t with
  | zero => rw [segment_zero]; rfl
  | succ t ih =>
    rw [h t (Nat.lt_succ_self t), segment_succ, Nat.zero_add,
      ih (fun u hu => h u (Nat.lt_succ_of_lt hu))]
    rfl

variable {X : Type*} [NormedAddCommGroup X] {M L ρ k : ℝ}
    {P Q : X → Period} {q : ℕ → X} {f t : ℕ} {z : ℕ → Pair}

/-- A Lipschitz family of period profiles, only on the region attained
by a stopped calculation. -/
structure Periods (P : X → Period) (K : Set X) (M L : ℝ) : Prop where
  valid : ∀ x ∈ K, Valid M (P x)
  move : ∀ x ∈ K, ∀ y ∈ K, Close (P x) (P y) (L * ‖x-y‖)

theorem through_flight {K : Set X}
    (hM : Real.exp 1 ≤ M) (hL : 0 ≤ L)
    (hρ : Slow (2*M) ρ) (hk : k^2 ≤ (2*M)⁻¹) (hk₀ : 0 ≤ k)
    (hP : Periods P K M L) (hQ : Periods Q K M L)
    (hq : ∀ u ≤ t, q u ∈ K)
    (hv : L * (∑ u ∈ range t, ‖q (u+1) - q u‖) ≤ 1)
    (hz : ∀ u < t, z (u+1) = advance ρ k (orbitAt P Q q f u) (z u)) :
    ‖z t‖ ≤ multiplier M * ‖z 0‖ ∧
    length (z t) ≤ multiplier M * length (z 0) := by
  let A := orbitAt P Q q f
  let e := fun u => L * ‖q (u+1)-q u‖
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm₀ := zero_le_one.trans hm
  have ha (u : ℕ) (hu : u ≤ t) : Valid M (A u) := by
    unfold A orbitAt
    split
    · exact hP.valid _ (hq u hu)
    · exact hQ.valid _ (hq u hu)
  have he (u : ℕ) : 0 ≤ e u := mul_nonneg hL (norm_nonneg _)
  have hs : ∑ u ∈ range (t-0), e (0+u) ≤ 1 := by
    simpa only [Nat.sub_zero, Nat.zero_add, e, mul_sum] using hv
  have hl (u : ℕ) (_ : 0 ≤ u) (_ : u < t) (hu : u < f) :
      Close (A u) (P (q u)) (M*(1/2:ℝ)^(f-u) + e u) := by
    have h := he u
    unfold A orbitAt
    rw [ite_eq_left hu]
    constructor
    · rw [sub_self, abs_zero]; positivity
    · intro v _; rw [sub_self, abs_zero]; positivity
  have hr (u : ℕ) (_ : 0 ≤ u) (_ : u < t) (hu : f < u) :
      Close (A u) (Q (q u)) (M*(1/2:ℝ)^(u-1-f) + e u) := by
    have h := he u
    unfold A orbitAt
    rw [ite_eq_right (not_lt.mpr hu.le)]
    constructor
    · rw [sub_self, abs_zero]; positivity
    · intro v _; rw [sub_self, abs_zero]; positivity
  have hc := single_reduced (A := A) (P := fun u => P (q u)) (Q := fun u => Q (q u))
    (f := f) (r := 1/2) hM hρ hk (by norm_num) (by norm_num) (Nat.zero_le t)
    (fun u _ hu => ha u hu.le)
    (fun u _ hu => hP.valid _ (hq u (hu.trans (clip_between (Nat.zero_le t) f).2)))
    (fun u _ hu => hQ.valid _ (hq u hu))
    (fun u _ _ => he u) hs hl hr
    (fun u _ hu _ => hP.move _ (hq _ hu) _ (hq _ hu.le))
    (fun u _ hu _ => hQ.move _ (hq _ hu) _ (hq _ hu.le))
  let d := fun u => ρ * k * (A u).duration
  let T := fun u => reduced k (A u) ρ
  have hd : ∀ u ∈ Ico 0 t, 0 ≤ d u :=
    fun u hu => mul_nonneg (mul_nonneg hρ.1.le hk₀)
      ((ha u (mem_Ico.mp hu).2.le).1.pos hm).le
  have hb := restored_bound (T := T) (Nat.zero_le t) hd hc
  rw [Nat.sub_zero] at hb
  rw [to_segment (T := withLoss T d) hz]
  exact ⟨(Cascade.Products.segment (withLoss T d) 0 t).le_of_opNorm_le hb.1 _, hb.2 _⟩

end Kirchhoff.Unified.Forecast
