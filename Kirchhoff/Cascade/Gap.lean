module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Kirchhoff.Cascade.Waiting
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option linter.concreteInstances false

/-!
# Elliptic returns and contraction through a gap

Cayley–Hamilton gives a real complex structure on the plane of each elliptic
return. This gives bounded powers in both directions, and represents the
scalar between two hyperbolic half-stays by a cosine with a phase depending
only on earlier choices.
-/

noncomputable section

namespace Kirchhoff.Cascade.Elliptic

open Finset Module Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

def tr (U : Op E) : ℝ := LinearMap.trace ℝ E U.toLinearMap

def angle (U : Op E) : ℝ := Real.arccos (tr U / 2)

def J (U : Op E) : Op E :=
  (Real.sin (angle U))⁻¹ • (U - Real.cos (angle U) • (1 : Op E))

def turn (A : Op E) (φ : ℝ) : Op E :=
  Real.cos φ • (1 : Op E) + Real.sin φ • A

structure Hyp (U : Op E) : Prop where
  det : LinearMap.det U.toLinearMap = 1
  elliptic : |tr U| < 2

variable {U : Op E}

theorem Hyp.cos_angle (h : Hyp U) : Real.cos (angle U) = tr U / 2 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h.elliptic
  exact Real.cos_arccos (by linarith) (by linarith)

theorem Hyp.sin_pos (h : Hyp U) : 0 < Real.sin (angle U) := by
  rw [angle, Real.sin_arccos, Real.sqrt_pos]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h.elliptic
  nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]

theorem Hyp.irrational (h : Hyp U)
    (hne : ∀ q : ℚ, tr U ≠ 2 * Real.cos (Real.pi * q)) :
    Irrational (angle U / Real.pi) := by
  rintro ⟨q,hq⟩
  apply hne q
  rw [hq, mul_div_cancel₀ _ Real.pi_ne_zero, h.cos_angle]
  ring

theorem Hyp.turn_eq (h : Hyp U) : turn (J U) (angle U) = U := by
  rw [turn, J, smul_inv_smul₀ h.sin_pos.ne']
  abel

section Dimension

variable [FiniteDimensional ℝ E]

theorem Hyp.quadratic (h : Hyp U) (hE : finrank ℝ E = 2) :
    U * U - tr U • U + (1 : Op E) = 0 := by
  have hcard := (finrank_eq_card_chooseBasisIndex ℝ E).symm.trans hE
  have hch := LinearMap.aeval_self_charpoly U.toLinearMap
  rw [LinearMap.charpoly_def, Matrix.charpoly_of_card_eq_two _ hcard,
    ← LinearMap.trace_eq_matrix_trace, LinearMap.det_toMatrix, h.det,
    map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, C_1, map_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sq] at hch
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hch x

theorem Hyp.J_sq (h : Hyp U) (hE : finrank ℝ E = 2) :
    J U * J U = -(1 : Op E) := by
  have hquad := h.quadratic hE
  have heq : U * U = (2 * Real.cos (angle U)) • U - 1 := by
    rw [h.cos_angle, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]
    exact sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left hquad) |>.trans (by abel)
  have hsq : (U - Real.cos (angle U) • 1) * (U - Real.cos (angle U) • 1) =
      -(Real.sin (angle U) ^ 2) • (1 : Op E) := by
    rw [sub_mul, mul_sub, mul_sub, heq, mul_smul_comm, mul_one, smul_mul_assoc,
      one_mul, smul_mul_assoc, one_mul, Real.sin_sq]
    module
  rw [J, smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul]
  have hs := h.sin_pos.ne'
  rw [show (Real.sin (angle U))⁻¹ * (Real.sin (angle U))⁻¹ *
        -(Real.sin (angle U) ^ 2) = -1 by field_simp, neg_one_smul]

end Dimension

@[simp] theorem turn_zero (A : Op E) : turn A 0 = 1 := by simp [turn]

theorem turn_add {A : Op E} (hA : A * A = -1) (φ ψ : ℝ) :
    turn A (φ + ψ) = turn A φ * turn A ψ := by
  simp only [turn, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hA, Real.cos_add, Real.sin_add]
  module

theorem turn_pow {A : Op E} (hA : A * A = -1) (φ : ℝ) (n : ℕ) :
    turn A φ ^ n = turn A (n * φ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, turn_add hA]

theorem norm_turn_le (A : Op E) (φ : ℝ) :
    ‖turn A φ‖ ≤ 1 + ‖A‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
      (ContinuousLinearMap.opNorm_le_bound _ one_pos.le (fun x => by simp))
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

def backward (U : Op E) := turn (J U) (-angle U)

section Powers

variable [FiniteDimensional ℝ E]

theorem Hyp.pow_eq (h : Hyp U) (hE : finrank ℝ E = 2) (n : ℕ) :
    U ^ n = turn (J U) (n * angle U) :=
  (congrArg (· ^ n) h.turn_eq).symm.trans (turn_pow (h.J_sq hE) _ _)

theorem Hyp.norm_pow_le (h : Hyp U) (hE : finrank ℝ E = 2) (n : ℕ) :
    ‖U ^ n‖ ≤ 1 + ‖J U‖ := by
  rw [h.pow_eq hE]
  exact norm_turn_le _ _

theorem Hyp.norm_backward_pow_le (h : Hyp U) (hE : finrank ℝ E = 2) (n : ℕ) :
    ‖backward U ^ n‖ ≤ 1 + ‖J U‖ := by
  rw [backward, turn_pow (h.J_sq hE)]
  exact norm_turn_le _ _

theorem Hyp.mul_backward (h : Hyp U) (hE : finrank ℝ E = 2) :
    U * backward U = 1 := by
  calc
    _ = turn (J U) (angle U) * turn (J U) (-angle U) := by rw [h.turn_eq]; rfl
    _ = 1 := by rw [← turn_add (h.J_sq hE), add_neg_cancel, turn_zero]

theorem Hyp.backward_mul (h : Hyp U) (hE : finrank ℝ E = 2) :
    backward U * U = 1 := by
  calc
    _ = turn (J U) (-angle U) * turn (J U) (angle U) := by rw [h.turn_eq]; rfl
    _ = 1 := by rw [← turn_add (h.J_sq hE), neg_add_cancel, turn_zero]

end Powers

/-- The real part gives the contraction at angle zero. The negative imaginary
part gives the contraction at a positive quarter-turn. -/
def amp (A : Op E) (w : E →L[ℝ] ℝ) (v : E) : ℂ := ⟨w v, -w (A v)⟩

theorem eval_turn (A : Op E) (w : E →L[ℝ] ℝ) (v : E) (φ : ℝ) :
    w (turn A φ v) = ‖amp A w v‖ * Real.cos (φ + (amp A w v).arg) := by
  rw [Real.cos_add, mul_sub, mul_left_comm, Complex.norm_mul_cos_arg, mul_left_comm,
    Complex.norm_mul_sin_arg]
  simp [amp, turn, sub_eq_add_neg]

theorem amp_continuous (A : Op E) :
    Continuous (fun p : (E →L[ℝ] ℝ) × E => amp A p.1 p.2) := by
  simp only [amp, Complex.mk_eq_add_mul_I]
  fun_prop

theorem amp_smul (A : Op E) (w : E →L[ℝ] ℝ) (v : E) (s t : ℝ) :
    amp A (s • w) (t • v) = (s * t) • amp A w v := by
  apply Complex.ext <;> simp [amp] <;> ring

theorem independent {A : Op E} (hA : A * A = -1) {v : E} (hv : v ≠ 0) :
    LinearIndependent ℝ ![A v, v] := by
  refine linearIndependent_fin2.mpr ⟨hv, ?_⟩
  intro c hc
  change c • v = A v at hc
  have hAv : A (A v) = -v := by
    change (A * A) v = -v
    rw [hA]
    rfl
  have hce : c * c = (-1 : ℝ) := by
    apply smul_left_injective ℝ hv
    simp only [← smul_smul, neg_one_smul]
    calc
      _ = c • A v := by rw [hc]
      _ = A (c • v) := by rw [map_smul]
      _ = -v := by rw [hc, hAv]
  nlinarith [sq_nonneg c]

theorem amp_ne_zero {A : Op E} (hA : A * A = -1) (hE : finrank ℝ E = 2)
    {w : E →L[ℝ] ℝ} {v : E} (hw : w ≠ 0) (hv : v ≠ 0) :
    amp A w v ≠ 0 := by
  intro h
  have hwv : w v = 0 := congrArg Complex.re h
  have hwA : -w (A v) = 0 := congrArg Complex.im h
  have he := (independent hA hv).span_eq_top_of_card_eq_finrank (by simp [hE])
  have hk : ⊤ ≤ LinearMap.ker w.toLinearMap := by
    rw [← he, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change w (![A v, v] i) = 0
    fin_cases i
    · exact neg_eq_zero.mp hwA
    · exact hwv
  exact hw (ContinuousLinearMap.ext fun x => hk (Submodule.mem_top (x := x)))

section Amplitude

variable [FiniteDimensional ℝ E]

theorem amp_lower {A : Op E} (hA : A * A = -1) (hE : finrank ℝ E = 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (w : E →L[ℝ] ℝ) (v : E), c * ‖w‖ * ‖v‖ ≤ ‖amp A w v‖ := by
  let := FiniteDimensional.proper ℝ E
  let := FiniteDimensional.proper ℝ (E →L[ℝ] ℝ)
  have hcomp := (isCompact_sphere (0 : E →L[ℝ] ℝ) 1).prod (isCompact_sphere (0 : E) 1)
  have hpos : ∀ p ∈ Metric.sphere (0 : E →L[ℝ] ℝ) 1 ×ˢ Metric.sphere (0 : E) 1,
      0 < ‖amp A p.1 p.2‖ := by
    rintro ⟨w,v⟩ ⟨hw,hv⟩
    refine norm_pos_iff.mpr (amp_ne_zero hA hE ?_ ?_)
    · rintro rfl
      simp at hw
    · rintro rfl
      simp at hv
  obtain ⟨c, hc, hc'⟩ := hcomp.exists_forall_le' (amp_continuous A).norm.continuousOn hpos
  refine ⟨c, hc, ?_⟩
  intro w v
  by_cases hw : w = 0
  · simp [hw]
  by_cases hv : v = 0
  · simp [hv]
  have hw' := norm_pos_iff.mpr hw
  have hv' := norm_pos_iff.mpr hv
  have hnorm := hc' (‖w‖⁻¹ • w, ‖v‖⁻¹ • v) (by
    simp [norm_smul, hw'.ne', hv'.ne'])
  dsimp only at hnorm
  rw [amp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hnorm
  field_simp at hnorm
  exact hnorm

end Amplitude

/-- The incoming vector is allowed to depend on the entire strict prefix of
the chronological waiting sequence. The outgoing covector is fixed. -/
abbrev Incoming (E : Type*) := (m : ℕ) → TestId → (Fin m → ℕ) → E
abbrev Outgoing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℕ → TestId → (E →L[ℝ] ℝ)

def phases (U : ℕ → TestId → Op E) (v : Incoming E) (w : Outgoing E) : Waiting.Phases :=
  fun m t past => (amp (J (U m t)) (w m t) (v m t past)).arg

/-- The two factors at the intermediate mark use the same return and wait. -/
def Crosses (c : ℝ) (U : ℕ → TestId → Op E) (v : Incoming E) (w : Outgoing E)
    (n : ℕ → ℕ) (m : ℕ) (t : TestId) : Prop :=
  let x := v m t (fun i => n i)
  c * ‖w m t‖ * ‖x‖ ≤ |w m t (((U m t ^ n m) * (U m t ^ n m)) x)|

section Gaps

variable [FiniteDimensional ℝ E]

theorem uniform_amp (hE : finrank ℝ E = 2) (S : Finset (Op E))
    (h : ∀ A ∈ S, Hyp A) :
    ∃ c : ℝ, 0 < c ∧ ∀ A ∈ S, ∀ (w : E →L[ℝ] ℝ) (v : E),
      c * ‖w‖ * ‖v‖ ≤ ‖amp (J A) w v‖ := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert A S _ ih =>
    obtain ⟨c, hpos, hc⟩ := ih (fun B hB => h B (mem_insert_of_mem hB))
    obtain ⟨d, hdpos, hd⟩ := amp_lower ((h A (mem_insert_self ..)).J_sq hE) hE
    refine ⟨min c d, lt_min hpos hdpos, ?_⟩
    intro B hB w v
    rcases mem_insert.mp hB with rfl | hB
    · exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right c d) (norm_nonneg w))
        (norm_nonneg v)).trans (hd w v)
    · exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left c d) (norm_nonneg w))
        (norm_nonneg v)).trans (hc B hB w v)

theorem Hyp.crosses (h : Hyp U) (hE : finrank ℝ E = 2) {w : E →L[ℝ] ℝ} {v : E}
    {c η : ℝ} (hη : 0 ≤ η) (hamp : c * ‖w‖ * ‖v‖ ≤ ‖amp (J U) w v‖)
    (n : ℕ)
    (hpass : η ≤ |Real.cos (2 * (n : ℝ) * angle U + (amp (J U) w v).arg)|) :
    c * η * ‖w‖ * ‖v‖ ≤ |w ((U ^ n * U ^ n) v)| := by
  rw [← pow_add, ← two_mul, h.pow_eq hE, Nat.cast_mul, Nat.cast_ofNat,
    eval_turn, abs_mul, abs_norm]
  calc
    _ = (c * ‖w‖ * ‖v‖) * η := by ring
    _ ≤ _ := mul_le_mul hamp hpass hη (norm_nonneg _)

/-- Uniform contraction away from zero through all nonadjacent hyperbolic
gaps, before any terminal cut. Both the lower factor and the integer window
are independent of `J`, the histories, and the finite generation count. -/
theorem simultaneous [Kirchhoff.Cascade.Growth] (K : ℕ) (hE : finrank ℝ E = 2) (S : Finset (Op E))
    (h : ∀ A ∈ S, Hyp A)
    (hne : ∀ A ∈ S, ∀ q : ℚ, tr A ≠ 2 * Real.cos (Real.pi * q)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (H : Label → ℕ → Prop) (U : ℕ → TestId → Op E),
        (∀ m, ∀ t ∈ waitingTests K H m, U m t ∈ S) →
        ∀ (v : Incoming E) (w : Outgoing E) (J₀ : ℕ), ∃ n : ℕ → ℕ,
          (∀ m, n m ∈ Icc (Waiting.base J₀ m) (Waiting.base J₀ m + 2 * (2 * K + 1))) ∧
          (∀ m, ∀ t ∈ waitingTests K H m, Crosses c U v w n m t) ∧
          (∀ N m, ∀ t ∈ finiteTests K N H m, Crosses c U v w n m t) := by
  classical
  have hirr : ∀ θ ∈ S.image angle, Irrational (θ / Real.pi) := by
    intro θ hθ
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hθ
    exact (h A hA).irrational (hne A hA)
  obtain ⟨η,hη,pick⟩ := Waiting.choose_waits K hirr
  obtain ⟨c,hc,hl⟩ := uniform_amp hE S h
  refine ⟨c * η, mul_pos hc hη, ?_⟩
  intro H U hu v w J₀
  obtain ⟨n, hw, hp, _⟩ := pick H (fun m t => angle (U m t))
    (fun m t ht => mem_image_of_mem _ (hu m t ht)) (phases U v w) J₀
  have hall : ∀ m, ∀ t ∈ waitingTests K H m, Crosses (c * η) U v w n m t := by
    intro m t ht
    have hm := hu m t ht
    exact (h _ hm).crosses hE hη.le (hl _ hm (w m t) (v m t (fun i => n i)))
      (n m) (hp m t ht)
  exact ⟨n, hw, hall, pass_all_truncations hall⟩

end Gaps

end Kirchhoff.Cascade.Elliptic
