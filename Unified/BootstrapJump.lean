module

public import Unified.BootstrapRadius
public import Unified.InverseDecay

@[expose] public section

/-!
# The internal jump of the moving reference

At a middle the two limits at a common value of the parameters are
the same marked pair. Only the actual truncation distances and the
change of parameter through the switch enter the bound. The radius
in this proof is always that of the arriving chronological node.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Cascade.Wiring (external)
open Damping.Waits Real

variable {K : Type} {S : K → Type} {M W : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k}
    {E : Type} [PseudoMetricSpace E]
    {μ α L J η B a R : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ}

def CommonMark (P : Reference m S E) (I : ∀ k, S k) (μ L : ℝ) (Q : Set E) : Prop :=
  ∀ e f : Fin M, f.val = e.val+1 → ∀ x ∈ Q, ∃ b : Plane,
    ‖P e (last _ _) x (I (m.kind e)) - b‖ ≤ L * exp (-μ * (m.right e:ℝ)) ∧
    ‖P f (first _ _) x (I (m.kind f)) - b‖ ≤ L * exp (-μ * (m.left f:ℝ))

def SwitchDrift (q : Parameters m E) (α J : ℝ) : Prop :=
  ∀ e f : Fin M, f.val = e.val+1 →
    dist (q e (last _ _)) (q f (first _ _)) ≤ J * exp (-(2*α) * (m.right e:ℝ))

theorem exp_le {n t : ℝ} (hα : 0 ≤ α) (hμ : α ≤ μ) (ht : 0 ≤ t) (hn : t ≤ n) :
    exp (-μ*n) ≤ exp (-α*t) := by
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul hμ hn ht (hα.trans hμ)

variable {P : Reference m S E} {q : Parameters m E} {Q : Set E}

theorem Regular.internal (hr : Regular P I α L Q) (e : Fin M) (i : Times m e)
    {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖P e i x (I (m.kind e)) - P e i y (I (m.kind e))‖ ≤ L * dist x y := by
  simpa [Profile.weight,Profile.exponent,Cascade.Wiring.external_internal]
    using hr e i (I (m.kind e)) x hx y hy

/-- First isolate the exponential estimate without dividing by a radius. -/
theorem CommonMark.local_jump (h : CommonMark P I μ L Q) (hr : Regular P I α L Q)
    (hα : 0 ≤ α) (hμ : α ≤ μ) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hq : ∀ e i, q e i ∈ Q) (hd : SwitchDrift q α J)
    {e f : Fin M} (hef : f.val = e.val+1) (hwait : m.right e ≤ m.left f) :
    ‖modelJump m I (evaluate P q) e‖ ≤
      (2+J)*L * exp (-α * (m.right e:ℝ)) := by
  let i := last (m.left e) (m.right e)
  let j := first (m.left f) (m.right f)
  obtain ⟨b,h₁,h₂⟩ := h e f hef _ (hq e i)
  have hu := hr.internal f j (hq e i) (hq f j)
  have he := (hd e f hef).trans (mul_le_mul_of_nonneg_left
    (exp_le hα (show α ≤ 2*α by linarith) (Nat.cast_nonneg _) le_rfl) hJ)
  have hx := h₁.trans (mul_le_mul_of_nonneg_left
    (exp_le hα hμ (Nat.cast_nonneg _) le_rfl) hL)
  have hy := h₂.trans (mul_le_mul_of_nonneg_left
    (exp_le hα hμ (Nat.cast_nonneg _) (Nat.cast_le.mpr hwait)) hL)
  rw [modelJump_eq m I _ hef,norm_sub_rev]
  have hz := (norm_sub_le_norm_sub_add_norm_sub b (P f j (q e i) (I (m.kind f)))
      (P f j (q f j) (I (m.kind f)))).trans
    (add_le_add ((norm_sub_rev _ _).trans_le hy)
      (hu.trans (mul_le_mul_of_nonneg_left he hL)))
  exact ((norm_sub_le_norm_sub_add_norm_sub _ b _).trans
    (add_le_add hx hz)).trans_eq (by ring)

variable {kind : Fin M → K}

/-- The lower bound of the short waits is used in the generation
of the middle, even if it is different from that of the step. -/
theorem jump (h : Schedule a R U S₀ H₀) (hp : Allowed S₀ H₀ W p)
    (hα : 0 ≤ α) (hμ : α ≤ μ) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (htr : Truncation a R 0 α η U S₀) (hB : (2+J)*L*η ≤ B)
    {P : Reference (layout kind S₀ H₀ p) S E} {q : Parameters (layout kind S₀ H₀ p) E}
    (hm : CommonMark P I μ L Q) (hr : Regular P I α L Q)
    (hq : ∀ e i, q e i ∈ Q) (hd : SwitchDrift q α J) :
    let n := layout kind S₀ H₀ p
    JumpBound n (fun e i => radius a R U S₀ H₀ p (node n e i))
      (modelJump n I (evaluate P q)) B := by
  intro n e f hef
  have hwait : n.right e ≤ n.left f := by
    change incoming S₀ H₀ (e.val+1) ≤ p f.val
    rw [← hef]
    exact (hp _).1
  have hi := (incoming_bounds h.Sle h.Smono h.Hmono h.upper
    (j := (e.val+1)/4) (m := e.val+1) (by omega) (by omega)).1
  have he : exp (-α * (n.right e:ℝ)) ≤ η * err U R a ((e.val+1)/4) := by
    refine (exp_le hα le_rfl (zero_le_one.trans (h.Sle _)) hi).trans ?_
    simpa only [sub_zero] using htr ((e.val+1)/4)
  have hs : node n e ((n.right e:ℤ)+1) = middle S₀ H₀ p (e.val+1) :=
    (layout_fits kind S₀ H₀ p).node_last_eq e
  have ht := (hm.local_jump hr hα hμ hL hJ hq hd hef hwait).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  change ‖modelJump n I (evaluate P q) e‖ ≤
    radius a R U S₀ H₀ p (node n e ((n.right e:ℤ)+1)) * B
  rw [hs,radius,nodeGen_middle,mul_comm _ B]
  exact ht.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hB (h.errpos _).le)

end Kirchhoff.Unified.Stage.Bootstrap
