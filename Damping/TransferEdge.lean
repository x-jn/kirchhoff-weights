module

public import Damping.TransferShift
public import Damping.TransferScale
public import Weights.OldEdge

@[expose] public section

/-!
# One damped edge and restoration of the physical factors

An interval need not include the flight. Even over a long half the
damping shear costs a single constant at each endpoint.
-/

noncomputable section
namespace Damping.Transfer

open Kirchhoff Kirchhoff.Cascade.Products
open Kirchhoff.Cascade.PassiveTransfer (Pair Op)
open Kirchhoff.Weights.Old Kirchhoff.Weights.Old.Period
open Finset Real

variable {M r ρ k : ℝ} {A P Q : ℕ → Period} {e : ℕ → ℝ} {s t f : ℕ}

theorem small_shear (hm : 1 ≤ M) (hk : k^2 ≤ (2*M)⁻¹) : |k| ≤ 1 := by
  have hb := hk.trans (inv_le_one_of_one_le₀ (by linarith))
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using hb)

theorem single_reduced (hM : Real.exp 1 ≤ M) (hρ : Slow (2*M) ρ)
    (hk : k^2 ≤ (2*M)⁻¹) (hr : 0 ≤ r) (hr' : r < 1) (hst : s ≤ t)
    (ha : ∀ u, s ≤ u → u < t → Valid M (A u))
    (hp : ∀ u, s ≤ u → u ≤ clip s t f → Valid M (P u))
    (hq : ∀ u, clip s t (f+1) ≤ u → u ≤ t → Valid M (Q u))
    (hε : ∀ u, s ≤ u → u < t → 0 ≤ e u)
    (he : ∑ u ∈ range (t-s), e (s+u) ≤ 1)
    (hleft : ∀ u, s ≤ u → u < t → u < f → Close (A u) (P u) (M*r^(f-u) + e u))
    (hright : ∀ u, s ≤ u → u < t → f < u → Close (A u) (Q u) (M*r^(u-1-f) + e u))
    (hlmove : ∀ u, s ≤ u → u < t → u < f → Close (P (u+1)) (P u) (e u))
    (hrmove : ∀ u, s ≤ u → u < t → f < u → Close (Q (u+1)) (Q u) (e u)) :
    Controlled (4 * edgeConst (2*M) r) (segment (fun u => reduced k (A u) ρ) s (t-s)) := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have h₂ : M ≤ 2*M := by linarith
  apply reduced_control (a := A) (ρ := fun _ => ρ) (small_shear hm hk)
  refine single_edge (p := fun u => shift k (P u)) (q := fun u => shift k (Q u))
    (f := f) (hM.trans h₂) hρ hr hr' hst
    (fun u hs ht => shift_valid hm hk (ha u hs ht))
    (fun u hs ht => shift_valid hm hk (hp u hs ht))
    (fun u hs ht => shift_valid hm hk (hq u hs ht)) hε he ?_ ?_
    (fun u hs ht hf => shift_close k (hlmove u hs ht hf))
    (fun u hs ht hf => shift_close k (hrmove u hs ht hf))
  · exact fun u hs ht hf => (shift_close k (hleft u hs ht hf)).mono
      (add_le_add (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hr _)) le_rfl)
  · exact fun u hs ht hf => (shift_close k (hright u hs ht hf)).mono
      (add_le_add (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hr _)) le_rfl)

def withLoss (T : ℕ → Op) (d : ℕ → ℝ) (u : ℕ) := Real.exp (-d u) • T u

theorem restore (T : ℕ → Op) (d : ℕ → ℝ) (s n : ℕ) (z : Pair) :
    segment (withLoss T d) s n z = scale d s (s+n) • segment T s n z := by
  induction n with
  | zero => rw [segment_zero, segment_zero, Nat.add_zero, scale_self, one_smul]
  | succ n ih =>
    rw [segment_succ, segment_succ, ← Nat.add_assoc, scale_succ]
    change Real.exp (-d (s+n)) • T (s+n) (segment (withLoss T d) s n z) =
      _ • T (s+n) (segment T s n z)
    rw [ih, map_smul, mul_smul]

theorem length_smul (c : ℝ) (z : Pair) :
    length (c • z) = |c| * length z := by
  apply (sq_eq_sq₀ (length_nonneg _) (mul_nonneg (abs_nonneg _) (length_nonneg _))).mp
  rw [length_sq, mul_pow, sq_abs, length_sq]
  change (c*z.1)^2 + (c*z.2)^2 = c^2 * (z.1^2 + z.2^2)
  ring

theorem restored_bound {T : ℕ → Op} {d : ℕ → ℝ} {C : ℝ} (hst : s ≤ t)
    (hd : ∀ u ∈ Ico s t, 0 ≤ d u) (hc : Controlled C (segment T s (t-s))) :
    ‖segment (withLoss T d) s (t-s)‖ ≤ C ∧
    ∀ z, length (segment (withLoss T d) s (t-s) z) ≤ C * length z := by
  have he := scale_future_le_one hst hd
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ hc.nonneg
    intro z
    rw [restore, Nat.add_sub_of_le hst, scaled_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hc.forward z)
  · intro z
    rw [restore, Nat.add_sub_of_le hst, length_smul, abs_of_pos scale_pos]
    exact (mul_le_of_le_one_left (length_nonneg _) he).trans (hc.euclideanForward z)

end Damping.Transfer
