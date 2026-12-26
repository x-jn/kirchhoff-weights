module

public import Weights.OldProduct

@[expose] public section

/-!
# Direct and reverse bounds in both norms

The product norm is convenient in the formalization. The Euclidean
norm gives the exact convention used for passive pairs in the paper.
Both bounds are obtained directly from the same distortion estimate.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.Products Gevrey.Averaging
open Cascade.PassiveTransfer (Pair Op)
open Finset Real Period

variable {M r u v δ c d : ℝ} {n : ℕ} {A B : Op}

def length (z : Pair) : ℝ := √(sq z)

theorem length_nonneg (z : Pair) : 0 ≤ length z := Real.sqrt_nonneg _

theorem length_sq (z : Pair) : length z ^ 2 = sq z := Real.sq_sqrt (sq_nonneg _)

theorem euclidean {x y : Pair} (hM : 1 ≤ M) (hu : Admissible M u) (hv : Admissible M v)
    (h : E v y ≤ Real.exp δ * E u x) :
    length y ≤ M * Real.exp (δ/2) * length x := by
  have hm := zero_le_one.trans hM
  have hx := length_nonneg x
  have h₁ : sq y ≤ M * E v y := by
    rw [E, quad_basic]
    exact hv.le_energy hM _ _
  have h₂ : E u x ≤ M * sq x := by
    rw [E, quad_basic]
    exact hu.energy_le hM _ _
  apply (sq_le_sq₀ (length_nonneg _) (by positivity)).mp
  rw [length_sq, mul_pow, mul_pow, length_sq, pow_two (Real.exp _), ← Real.exp_add, add_halves]
  exact h₁.trans ((mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)) hm).trans_eq (by ring))

/-- Uniform bounds on forward and backward propagation, both for the
ambient product norm and for the Euclidean norm. -/
structure Controlled (c : ℝ) (A : Op) : Prop where
  nonneg : 0 ≤ c
  forward : ∀ z, ‖A z‖ ≤ c * ‖z‖
  backward : ∀ z, ‖z‖ ≤ c * ‖A z‖
  euclideanForward : ∀ z, length (A z) ≤ c * length z
  euclideanBackward : ∀ z, length z ≤ c * length (A z)

namespace Controlled

theorem norm (h : Controlled c A) : ‖A‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ h.nonneg h.forward

theorem mono (h : Controlled c A) (hle : c ≤ d) : Controlled d A :=
  ⟨h.nonneg.trans hle,
    fun z => (h.forward z).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
    fun z => (h.backward z).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
    fun z => (h.euclideanForward z).trans (mul_le_mul_of_nonneg_right hle (length_nonneg _)),
    fun z => (h.euclideanBackward z).trans (mul_le_mul_of_nonneg_right hle (length_nonneg _))⟩

theorem mul (h : Controlled c A) (h' : Controlled d B) : Controlled (c*d) (A*B) := by
  refine ⟨mul_nonneg h.nonneg h'.nonneg, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [mul_assoc]
    exact (h.forward (B z)).trans (mul_le_mul_of_nonneg_left (h'.forward z) h.nonneg)
  · intro z
    rw [mul_comm c, mul_assoc]
    exact (h'.backward z).trans (mul_le_mul_of_nonneg_left (h.backward (B z)) h'.nonneg)
  · intro z
    rw [mul_assoc]
    exact (h.euclideanForward (B z)).trans
      (mul_le_mul_of_nonneg_left (h'.euclideanForward z) h.nonneg)
  · intro z
    rw [mul_comm c, mul_assoc]
    exact (h'.euclideanBackward z).trans
      (mul_le_mul_of_nonneg_left (h.euclideanBackward (B z)) h'.nonneg)

theorem one : Controlled 1 1 := by
  refine ⟨zero_le_one, ?_, ?_, ?_, ?_⟩ <;> intro z <;> rw [one_mul] <;> exact le_rfl

theorem of_distortion (hM : 1 ≤ M) (hu : Admissible M u) (hv : Admissible M v)
    (h : ∀ z, Distortion δ (E u z) (E v (A z))) :
    Controlled (2*M*Real.exp (δ/2)) A := by
  have hm := zero_le_one.trans hM
  have hb : M * Real.exp (δ/2) ≤ 2*M * Real.exp (δ/2) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine ⟨by positivity, fun z => (two_sided hM hu hv (h z)).1,
    fun z => (two_sided hM hu hv (h z)).2, ?_, ?_⟩
  · exact fun z => (euclidean hM hu hv (h z).forward).trans
      (mul_le_mul_of_nonneg_right hb (length_nonneg _))
  · exact fun z => (euclidean hM hv hu (h z).backward).trans
      (mul_le_mul_of_nonneg_right hb (length_nonneg _))

end Controlled

theorem controlled_generations {g : ℕ → Generation} {ρ S : ℕ → ℝ}
    (hM : Real.exp 1 ≤ M) (hr : 0 ≤ r) (hr' : r < 1)
    (hg : ∀ j ≤ n, (g j).Valid M r (S j))
    (hs : ∀ j ≤ n, Period.Slow M (ρ j)) (hS : ∀ j ≤ n, 1 ≤ S j)
    (he : totalError g n ≤ 1) :
    Controlled (prefactor M * Real.exp (Generation.rate M r *
      (∑ j ∈ range (n+1), ρ j*S j)/2)) (generations g ρ n) := by
  have hm := (Real.one_le_exp zero_le_one).trans hM
  have hm0 := zero_le_one.trans hm
  have h₀ := (hg 0 (Nat.zero_le _)).mean 0 (Nat.zero_le _)
  have hn := (hg n le_rfl).mean _ le_rfl
  have h := Controlled.of_distortion hm h₀ hn (generations_distortion hM hr hr' hg hs hS)
  refine h.mono ?_
  rw [prefactor, mul_assoc (2*M), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith only [mul_le_of_le_one_right (driftRate_nonneg hm0) he]

end Kirchhoff.Weights.Old
