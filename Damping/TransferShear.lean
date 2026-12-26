module

public import Damping.TransferBasic
public import Weights.OldControl

@[expose] public section

/-!
# A single shear on a reduced passive product

At fixed physical label the ratio k of damping to frequency is
independent of the choice of clock. Shearing by k makes the reduced
oscillator an undamped one with coefficient c-k². Applying the same
constant translation to the ideal coefficient preserves all differences.
-/

noncomputable section

namespace Damping.Transfer

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Products
open Kirchhoff.Cascade.PassiveTransfer (Op Pair)
open Kirchhoff.Weights.Old
open Set Real

variable {k ρ d T : ℝ} {c x v : ℝ → ℝ}

def shear (k : ℝ) : Op :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ + k • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem shear_apply (k : ℝ) (z : Pair) : shear k z = (z.1, z.2 + k*z.1) := rfl

theorem shear_cancel (k : ℝ) (z : Pair) : shear (-k) (shear k z) = z := by
  simp [shear_apply]

theorem shear_mul (k : ℝ) : shear (-k) * shear k = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  exact shear_cancel k z

theorem shear_mul' (k : ℝ) : shear k * shear (-k) = 1 := by
  simpa using shear_mul (-k)

theorem shear_area (k : ℝ) : Area (shear k) := by
  intro z w
  simp only [shear_apply, Hill.wedge]
  ring

def shift (k : ℝ) (p : Period) : Period := ⟨p.duration, fun u => p.curve u - k^2⟩

def reduced (k : ℝ) (p : Period) (ρ : ℝ) :=
  shear (-k) * (shift k p).U ρ * shear k

theorem reduced_apply (k : ℝ) (p : Period) (ρ : ℝ) (z : Pair) :
    reduced k p ρ z = shear (-k) ((shift k p).U ρ (shear k z)) := rfl

theorem shifted_eq (c : ℝ → ℝ) (T k : ℝ) :
    shift k (Period.ofPhysical c T) = Period.ofPhysical (fun u => c u-k^2) T := rfl

theorem reduced_physical (hc : Continuous c) (T ρ k : ℝ) (z : Pair) :
    reduced k (Period.ofPhysical c T) ρ z =
      shear (-k) (PassiveTransfer.transfer (fun u => c u-k^2) ρ 0 T (shear k z)) := by
  rw [reduced_apply, shifted_eq, Period.U_physical (show Continuous (fun u => c u-k^2) from hc.sub continuous_const)]

theorem reduced_zero (hc : Continuous c) (ρ k : ℝ) :
    reduced k (Period.ofPhysical c 0) ρ = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  rw [reduced_physical hc, PassiveTransfer.transfer_self (show Continuous (fun u => c u-k^2) from hc.sub continuous_const)]
  exact shear_cancel k z

/-- The conjugated transfer solves the actual reduced equations. -/
theorem reduced_solves {I : Set ℝ} (hc : Continuous c) (hd : d = ρ*k) (z : Pair) (t : ℝ) :
    ReducedAt I ρ d c (fun u => (reduced k (Period.ofPhysical c u) ρ z).1)
      (fun u => (reduced k (Period.ofPhysical c u) ρ z).2) t := by
  let q := fun u => c u - k^2
  let w := fun u => PassiveTransfer.transfer q ρ 0 u (shear k z)
  have hs := PassiveTransfer.solves (show Continuous q from hc.sub continuous_const)
    ρ 0 (shear k z) t
  have hx : HasDerivWithinAt (fun u => (w u).1) (ρ * (w t).2) I t := hs.1.hasDerivWithinAt
  have hy : HasDerivWithinAt (fun u => (w u).2) (-ρ * (c t-k^2) * (w t).1) I t :=
    hs.2.hasDerivWithinAt
  simp only [reduced_physical hc, shear_apply]
  change ReducedAt I ρ d c (fun u => (w u).1) (fun u => (w u).2 + -k*(w u).1) t
  subst d
  constructor
  · convert hx using 1
    ring
  · convert hy.add (hx.const_mul (-k)) using 1
    ring

/-- Any prescribed solution on the closed arc gives this same transfer,
with no assumptions on an extension beyond the endpoints. -/
theorem reduced_identify (hc : Continuous c) (hT : 0 ≤ T)
    (hz : ∀ t ∈ Icc 0 T, ReducedAt (Icc 0 T) ρ d c x v t) (hd : d = ρ*k) :
    (x T, v T) = reduced k (Period.ofPhysical c T) ρ (x 0, v 0) := by
  let q := fun u => c u-k^2
  have hq : Continuous q := hc.sub continuous_const
  let w := fun u => (x u, v u + k*x u)
  have hs : Hill.Solves q T ρ w := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨hx, hy⟩ := (hz t ht).shear hd
      exact (hx.prodMk hy).continuousWithinAt
    · intro t ht
      exact ((hz t (Ioo_subset_Icc_self ht)).shear hd).1.hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    · intro t ht
      exact ((hz t (Ioo_subset_Icc_self ht)).shear hd).2.hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
  have he := hs.unique (Hill.column_solves hq.continuousOn hT ρ (w 0))
    hq.continuousOn (Hill.column_zero ..).symm (right_mem_Icc.mpr hT)
  have hu : PassiveTransfer.transfer q ρ 0 T (w 0) = w T := by
    simpa only [PassiveTransfer.transfer, zero_add, sub_zero] using
      (PassiveTransfer.fundamental_pos hq ρ (w 0) hT).trans he.symm
  rw [reduced_physical hc]
  change (x T,v T) = shear (-k) (PassiveTransfer.transfer q ρ 0 T (w 0))
  rw [hu]
  exact (shear_cancel k (x T, v T)).symm

theorem damped_identify (hc : Continuous c) (hT : 0 ≤ T)
    (hz : ∀ t ∈ Icc 0 T, DampedAt (Icc 0 T) ρ d c x v t) (hd : d = ρ*k) :
    (x T, v T) = Real.exp (-d*T) • reduced k (Period.ofPhysical c T) ρ (x 0, v 0) := by
  have h := reduced_identify hc hT (fun t ht => (hz t ht).reduce) hd
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  rw [← h]
  change (x T,v T) = Real.exp (-d*T) • (Real.exp (d*T) • (x T,v T))
  rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

/-- All intermediate shears cancel even when ρ changes on every step. -/
theorem reduced_segment (k : ℝ) (a : ℕ → Period) (ρ : ℕ → ℝ) (s n : ℕ) :
    segment (fun j => reduced k (a j) (ρ j)) s n =
      shear (-k) * segment (fun j => (shift k (a j)).U (ρ j)) s n * shear k := by
  induction n with
  | zero => rw [segment_zero, segment_zero, mul_one, shear_mul]
  | succ n ih =>
    rw [segment_succ, segment_succ, ih, reduced]
    simp only [mul_assoc, ← mul_assoc (shear k) (shear (-k)), shear_mul', one_mul]

end Damping.Transfer
