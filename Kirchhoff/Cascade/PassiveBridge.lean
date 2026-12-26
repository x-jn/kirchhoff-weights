module

public import Kirchhoff.Cascade.Period
public import Kirchhoff.Cascade.Gluing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Identification of the passive return blocks

On a finite modal trajectory the transfer derived from the passive differential
equation agrees with the two tangent columns of the zero extension. The same
matrix and its inverse act on the endpoint data in the matching problem.
Signs, ambient zero modes, and the choice of generation time unit do not
affect a common physical return on a shared marked orbit.
-/

noncomputable section

open Set

namespace Kirchhoff.Cascade

open Modal

variable {T ρ : ℝ} {q x v : ℝ → ℝ}

/-- Embed a two-sided differentiable passive trajectory in the closed-arc convention. -/
theorem Hill.of_passive (h : Passive.Solves ρ q x v 0 T) (hT : 0 ≤ T) :
    Hill.Solves q T ρ (fun s => (x s, v s)) := by
  exact Hill.solves_of_deriv
    (fun t ht => (h t (by rwa [uIcc_of_le hT])).1)
    (fun t ht => (h t (by rwa [uIcc_of_le hT])).2)

theorem Hill.of_passive_eq (h : Passive.Solves ρ q x v 0 T)
    (hq : ContinuousOn q (Icc 0 T)) (hT : 0 ≤ T) :
    (x T, v T) = Hill.column q ρ (x 0, v 0) T :=
  (Hill.of_passive h hT).unique (Hill.column_solves hq hT ρ (x 0, v 0)) hq
    (Hill.column_zero ..).symm (right_mem_Icc.mpr hT)

namespace Gluing.Frame

variable {U : Gluing.Frame}

/-- The two-column frame at the end of the trial arc. -/
def matrix (U : Gluing.Frame) (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![U.a T, U.b T; U.c T, U.d T]

theorem Solves.matrix_eq (h : U.Solves ρ q T) (hq : ContinuousOn q (Icc 0 T))
    (hT : 0 ≤ T) : U.matrix T = Hill.transfer q T ρ := by
  obtain ⟨h₁, h₂, ha, hc, hb, hd⟩ := h
  have f := Hill.of_passive_eq h₁ hq hT
  have g := Hill.of_passive_eq h₂ hq hT
  rw [ha, hc] at f
  rw [hb, hd] at g
  rw [Hill.transfer, ← f, ← g]
  rfl

theorem Solves.push_eq_mulVec (h : U.Solves ρ q T) (hq : ContinuousOn q (Icc 0 T))
    (hT : 0 ≤ T) (p : Gluing.Pair) :
    Hill.vec (U.push T p) = (Hill.transfer q T ρ).mulVec (Hill.vec p) := by
  rw [← h.matrix_eq hq hT]
  funext i
  fin_cases i <;> simp [Hill.vec, matrix, push, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem Solves.pull_eq_mulVec (h : U.Solves ρ q T) (hq : ContinuousOn q (Icc 0 T))
    (hT : 0 ≤ T) (p : Gluing.Pair) :
    Hill.vec (U.pull T p) = ((Hill.transfer q T ρ)⁻¹).mulVec (Hill.vec p) := by
  rw [Matrix.inv_def, Hill.det_transfer hq hT, Ring.inverse_one, one_smul,
    ← h.matrix_eq hq hT, matrix, Matrix.adjugate_fin_two_of]
  funext i
  fin_cases i <;> simp [Hill.vec, pull, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

end Gluing.Frame

namespace Hill

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {β : ℝ} {h : ι → ℝ} {z : Modal.State ι}

/-- The same coefficient that governs every finite trial and active return. -/
def profile (β : ℝ) (h : ι → ℝ) (z : Modal.State ι) (s : ℝ) : ℝ :=
  Modal.coeff β (flow β h z s)

theorem profile_continuous (β : ℝ) (h : ι → ℝ) (z : Modal.State ι) :
    Continuous (profile β h z) :=
  (contDiff_coeff β 1).continuous.comp (contDiff_flow β h z).continuous

theorem profile_positive (hβ : 0 < β) (h : ι → ℝ) (z : Modal.State ι) (s : ℝ) :
    0 < profile β h z s :=
  add_pos_of_pos_of_nonneg hβ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Identification with the variation of a zero extension. -/
theorem passiveColumn_eq (β : ℝ) (h : ι → ℝ) (z : Modal.State ι)
    (ρ : ℝ) (p : ℝ × ℝ) (hT : 0 ≤ T) :
    passiveColumn β h z ρ p T = column (profile β h z) ρ p T := by
  have hh := of_passive_eq (passiveColumn_solves β h z ρ p 0 T)
    (profile_continuous β h z).continuousOn hT
  simpa only [passiveColumn_zero, Prod.mk.eta] using! hh

/-- In particular the external diagonal block is the passive return tested
by the resonance exclusion, for arbitrary spectator frequency. -/
theorem normal_block (β : ℝ) (h : ι → ℝ) (z : Modal.State ι)
    (ρ : ℝ) (p : ℝ × ℝ) (hT : 0 ≤ T) :
    vec (passiveColumn β h z ρ p T) =
      (transfer (profile β h z) T ρ).mulVec (vec p) := by
  rw [passiveColumn_eq β h z ρ p hT, transfer_apply (profile_continuous β h z).continuousOn hT]

theorem transfer_as_matrix (β : ℝ) (h : ι → ℝ) (z : Modal.State ι)
    (ρ : ℝ) (p : ℝ × ℝ) (hT : 0 ≤ T) :
    vec (passiveTransfer β h z ρ T p) =
      (transfer (profile β h z) T ρ).mulVec (vec p) := by
  rw [passiveTransfer_apply, normal_block β h z ρ p hT]

theorem trial_matrix (β : ℝ) (h : ι → ℝ) (z : Modal.State ι) (i : ι) (hT : 0 ≤ T) :
    (Gluing.transfer β h z i).matrix T = transfer (profile β h z) T (h i) :=
  (Gluing.transfer_solves β h z i T).matrix_eq (profile_continuous β h z).continuousOn hT

theorem trial_push (β : ℝ) (h : ι → ℝ) (z : Modal.State ι)
    (i : ι) (hT : 0 ≤ T) (p : ℝ × ℝ) :
    vec ((Gluing.transfer β h z i).push T p) =
      (transfer (profile β h z) T (h i)).mulVec (vec p) :=
  (Gluing.transfer_solves β h z i T).push_eq_mulVec (profile_continuous β h z).continuousOn hT p

theorem trial_pull (β : ℝ) (h : ι → ℝ) (z : Modal.State ι)
    (i : ι) (hT : 0 ≤ T) (p : ℝ × ℝ) :
    vec ((Gluing.transfer β h z i).pull T p) =
      ((transfer (profile β h z) T (h i))⁻¹).mulVec (vec p) :=
  (Gluing.transfer_solves β h z i T).pull_eq_mulVec (profile_continuous β h z).continuousOn hT p

/-- The excluded set for a finite trajectory is evaluated on its true transfer. -/
theorem profile_exclusions (hβ : 0 < β) (h : ι → ℝ) (z : Modal.State ι) (hT : 0 < T) :
    Set.Countable {r : ℝ | ∃ u : ℚ,
      (transfer (profile β h z) T r).trace = 2 * Real.cos (Real.pi * (u : ℝ))} := by
  have hc := (profile_continuous β h z).continuousOn (s := Icc 0 T)
  simp_rw [trace_transfer hc hT.le]
  exact resonant_countable hc hT (fun s _ => profile_positive hβ h z s)


/-- Zero extensions agree on the coefficient, including independent sign lifts.
Only the common support frequencies are specified in the larger system. -/
theorem lifted_profile (j : ι ↪ κ) {H e : κ → ℝ} {a : ℝ}
    (hH : ∀ i, H (j i) = a * h i) (he : ∀ k, e k ^ 2 = 1)
    (β : ℝ) (z : Modal.State ι) :
    profile β H (reflectPairs e (liftState j z)) = fun s => profile β h z (a * s) := by
  have hH' : ∀ i, H (j i) = (a • h) i := hH
  funext s
  rw [profile, flow_reflect he, coeff_reflect he, flow_lift j hH', coeff_liftState, flow_dilate]
  rfl

theorem lifted_transfer (j : ι ↪ κ) {H e : κ → ℝ} {a : ℝ}
    (ha : 0 < a) (hH : ∀ i, H (j i) = a * h i) (he : ∀ k, e k ^ 2 = 1)
    (β : ℝ) (z : Modal.State ι) (ρ : ℝ) (hT : 0 ≤ T) :
    transfer (profile β H (reflectPairs e (liftState j z))) (T / a) (a * ρ) =
      transfer (profile β h z) T ρ := by
  rw [lifted_profile j hH he]
  exact transfer_dilate (profile_continuous β h z).continuousOn hT ha ρ

/-- Agreement of one passive block across two sections. The ambient index types
may differ and neither transfer needs an inverse change of phase coordinates. -/
theorem shared_transfer {κ' : Type*} [Fintype κ'] (j : ι ↪ κ) (k : ι ↪ κ')
    {H e : κ → ℝ} {H' e' : κ' → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hH : ∀ i, H (j i) = a * h i) (he : ∀ i, e i ^ 2 = 1)
    (hH' : ∀ i, H' (k i) = b * h i) (he' : ∀ i, e' i ^ 2 = 1)
    (β : ℝ) (z : Modal.State ι) (ρ : ℝ) (hT : 0 ≤ T) :
    transfer (profile β H (reflectPairs e (liftState j z))) (T / a) (a * ρ) =
      transfer (profile β H' (reflectPairs e' (liftState k z))) (T / b) (b * ρ) :=
  (lifted_transfer j ha hH he β z ρ hT).trans (lifted_transfer k hb hH' he' β z ρ hT).symm

/-- A signed reduced return induces a periodic coefficient. -/
theorem profile_periodic {e : ι → ℝ} (he : ∀ i, e i ^ 2 = 1)
    (hp : flow β h z T = reflectPairs e z) : Function.Periodic (profile β h z) T := by
  intro s
  rw [profile, signed_translate he hp, coeff_reflect he]
  rfl

/-- The full period obtained by repeating a signed return twice, then taking
the same number of periods on both sides of a chosen mark. -/
theorem physical_power {e : ι → ℝ} (he : ∀ i, e i ^ 2 = 1)
    (hp : flow β h z T = reflectPairs e z) (hT : 0 < T) (ρ : ℝ) (n : ℕ) :
    Function.Periodic (flow β h z) (2 * T) ∧
    transfer (profile β h z) (n * (2 * T)) ρ = (transfer (profile β h z) T ρ) ^ (n * 2) := by
  refine ⟨periodic_of_signed he hp, ?_⟩
  have hpow := transfer_periods (profile_continuous β h z) (profile_periodic he hp) hT.le ρ
    (n * 2)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hpow

/-- Two halves of a shared period stay use one and the same matrix. -/
theorem both_halves (hp : flow β h z T = z) (hT : 0 < T) (ρ : ℝ) (n : ℕ) :
    transfer (profile β h z) (n * T) ρ * transfer (profile β h z) (n * T) ρ =
      (transfer (profile β h z) T ρ) ^ (2 * n) := by
  have hc : Function.Periodic (profile β h z) T :=
    fun s => congrArg (Modal.coeff β) (periodic_of_return hp s)
  rw [transfer_periods (profile_continuous β h z) hc hT.le, ← pow_add, two_mul]

end Hill
end Kirchhoff.Cascade
