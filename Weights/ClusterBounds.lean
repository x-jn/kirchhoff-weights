module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer estimates on a finite history of arcs

Each arc is parametrized on the unit interval. Its duration and the inverse
frequency scale are included in its operator-valued coefficient. The bounds
use sums of local bounds, with no factor depending on the number of arcs.
The terminal value is stored as the initial value of the next arc, which
also handles the empty history.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Finset Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Trace (E : Type*) := ℕ → ℝ → E

/-- Frequency and twice the rescaled damping. The undamped case
uses a zero second coordinate. -/
abbrev Param := ℝ × ℝ

/-- Operator-valued linear dependence on both spectral coordinates. -/
abbrev Family (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Param →L[ℝ] E →L[ℝ] E

abbrev Kernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℕ → ℝ → Family E

/-- Integrated upper bound from one majorant on each unit interval. -/
def cost (n : ℕ) (a : ℕ → ℝ) : ℝ := ∑ i ∈ range n, a i

theorem cost_nonneg {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i < n, 0 ≤ a i) :
    0 ≤ cost n a :=
  sum_nonneg fun i hi => ha i (mem_range.mp hi)

theorem cost_succ (n : ℕ) (a : ℕ → ℝ) : cost (n+1) a = cost n a + a n :=
  sum_range_succ a n

/-- Only continuity on each arc and matching endpoints. -/
structure Linked (n : ℕ) (Y : Trace E) : Prop where
  cont : ∀ i < n, ContinuousOn (Y i) (Icc 0 1)
  join : ∀ i < n, Y (i+1) 0 = Y i 1

def Within (n : ℕ) (Y : Trace E) (P : ℝ) : Prop :=
  (∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1, ‖Y i t‖ ≤ P) ∧ ‖Y n 0‖ ≤ P

def Controls (n : ℕ) (K : Kernel E) (a : ℕ → ℝ) : Prop :=
  ∀ i < n, ∀ t ∈ Ico (0 : ℝ) 1, ‖K i t‖ ≤ a i

/-- The linear equation on each arc, with initial condition at node zero. -/
structure Solves (n : ℕ) (K : Kernel E) (ω : Param) (z : E) (Y : Trace E)
    : Prop extends Linked n Y where
  init : Y 0 0 = z
  ode : ∀ i < n, ∀ t ∈ Ico (0 : ℝ) 1,
    HasDerivWithinAt (Y i) (K i t ω (Y i t)) (Ici t) t

variable {n : ℕ} {X Y X' : Trace E} {K L : Kernel E} {a d : ℕ → ℝ}
  {P Q Λ b : ℝ} {ω σ : Param} {z w : E}

omit [NormedSpace ℝ E] in
theorem Linked.sub (h : Linked n X) (g : Linked n Y) : Linked n (X - Y) where
  cont i hi := (h.cont i hi).sub (g.cont i hi)
  join i hi := by simp only [Pi.sub_apply, h.join i hi, g.join i hi]

omit [NormedSpace ℝ E] in
theorem Within.mono (h : Within n X P) (hp : P ≤ Q) : Within n X Q :=
  ⟨fun i hi t ht => (h.1 i hi t ht).trans hp, h.2.trans hp⟩

theorem Controls.nonneg (h : Controls n K a) (i : ℕ) (hi : i < n) : 0 ≤ a i :=
  (norm_nonneg (K i 0)).trans (h i hi 0 ⟨le_rfl, zero_lt_one⟩)

theorem Controls.cost_nonneg (h : Controls n K a) : 0 ≤ cost n a :=
  Cluster.cost_nonneg h.nonneg

/-- The inhomogeneous term can be bounded without dividing by the local
coefficient. This also permits intervals on which the coefficient vanishes. -/
theorem unit_gronwall {u v k : ℝ} (hv : 0 ≤ v) (hk : 0 ≤ k) :
    gronwallBound u k v 1 ≤ (u + v) * exp k := by
  rcases hk.eq_or_lt with hk | hk
  · subst k
    simp [gronwallBound_K0]
  simp only [gronwallBound_of_K_ne_0 hk.ne', mul_one, add_mul]
  apply add_le_add le_rfl
  have aux := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-k)) (exp_pos k).le
  rw [← Real.exp_add, neg_add_cancel, exp_zero] at aux
  have hexp : exp k - 1 ≤ exp k * k := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hk, mul_assoc]
  exact mul_le_mul_of_nonneg_left hexp hv

/-- Finite-piece Grönwall estimate. Each step costs its own exponential.
The result holds throughout all pieces, including the final node. -/
theorem linked_gronwall (h : Linked n X)
    (hder : ∀ i < n, ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (X i) (X' i t) (Ici t) t)
    (ha : ∀ i < n, 0 ≤ a i) (hd : ∀ i < n, 0 ≤ d i)
    (h0 : ‖X 0 0‖ ≤ P)
    (hb : ∀ i < n, ∀ t ∈ Ico (0 : ℝ) 1,
      ‖X' i t‖ ≤ a i * ‖X i t‖ + d i) :
    Within n X ((P + cost n d) * exp (cost n a)) := by
  induction n with
  | zero =>
    refine ⟨fun i hi => (Nat.not_lt_zero _ hi).elim, ?_⟩
    simpa [cost] using h0
  | succ n ih =>
    have hh : Linked n X :=
      ⟨fun i hi => h.cont i (Nat.lt_succ_of_lt hi), fun i hi => h.join i (Nat.lt_succ_of_lt hi)⟩
    have hin := ih hh (fun i hi => hder i (Nat.lt_succ_of_lt hi))
      (fun i hi => ha i (Nat.lt_succ_of_lt hi))
      (fun i hi => hd i (Nat.lt_succ_of_lt hi))
      (fun i hi => hb i (Nat.lt_succ_of_lt hi))
    let R := (P + cost n d) * exp (cost n a)
    have hR : ‖X n 0‖ ≤ R := hin.2
    have hp := (norm_nonneg _).trans hR
    have hp' := ha n (Nat.lt_succ_self _)
    have hv := hd n (Nat.lt_succ_self _)
    have hstep : (R + d n) * exp (a n) ≤
        (P + cost (n+1) d) * exp (cost (n+1) a) := by
      rw [cost_succ, cost_succ, exp_add, ← mul_assoc, ← add_assoc]
      rw [add_mul (P + cost n d)]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact add_le_add le_rfl (le_mul_of_one_le_right hv (Real.one_le_exp
        (cost_nonneg fun i hi => ha i (Nat.lt_succ_of_lt hi))))
    have hold : R ≤ (P + cost (n+1) d) * exp (cost (n+1) a) :=
      (le_add_of_nonneg_right hv).trans
        ((le_mul_of_one_le_right (add_nonneg hp hv) (Real.one_le_exp hp')).trans hstep)
    have hnew (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖X n t‖ ≤ (P + cost (n+1) d) * exp (cost (n+1) a) := by
      have hg := norm_le_gronwallBound_of_norm_deriv_right_le
        (h.cont n (Nat.lt_succ_self _)) (hder n (Nat.lt_succ_self _)) hR
        (hb n (Nat.lt_succ_self _)) t ht
      rw [sub_zero] at hg
      exact hg.trans ((gronwallBound_mono hp hv hp' ht.2).trans
        ((unit_gronwall hv hp').trans hstep))
    constructor
    · intro i hi t ht
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi'
      · exact hnew t ht
      exact (hin.1 i hi' t ht).trans hold
    · rw [h.join n (Nat.lt_succ_self _)]
      exact hnew 1 ⟨zero_le_one, le_rfl⟩

theorem op_param_bound {A : Family E} {v : E} {p r : ℝ}
    (hω : ‖ω‖ ≤ Λ) (hA : ‖A‖ ≤ p) (hv : ‖v‖ ≤ r) :
    ‖A ω v‖ ≤ Λ * p * r := by
  have hp := (norm_nonneg A).trans hA
  have hΛ := (norm_nonneg ω).trans hω
  have h := (A.le_opNorm ω).trans (mul_le_mul hA hω (norm_nonneg ω) hp)
  rw [mul_comm p Λ] at h
  exact ((A ω).le_opNorm v).trans (mul_le_mul h hv (norm_nonneg _) (mul_nonneg hΛ hp))

theorem Solves.bound (h : Solves n K ω z X) (hK : Controls n K a)
    (hω : ‖ω‖ ≤ Λ) (hz : ‖z‖ ≤ P) :
    Within n X (P * exp (Λ * cost n a)) := by
  have hΛ := (norm_nonneg ω).trans hω
  have h0 : ‖X 0 0‖ ≤ P := h.init ▸ hz
  have hu := linked_gronwall (a := fun i => Λ * a i) (d := fun _ => 0)
    (X' := fun i t => K i t ω (X i t)) h.toLinked h.ode
    (fun i hi => mul_nonneg hΛ (hK.nonneg i hi)) (fun _ _ => le_rfl) h0
    (fun i hi t ht => by
      rw [add_zero]
      exact op_param_bound hω (hK i hi t ht) le_rfl)
  simpa only [cost, sum_const_zero, add_zero, mul_sum] using hu

end Kirchhoff.Weights.Cluster
