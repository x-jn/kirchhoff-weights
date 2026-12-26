module

public import Unified.StageItinerary
public import Unified.InverseCoupled
public import Weights.InverseClosed

@[expose] public section

/-!
# Passing from the extension box to the pure radius

The reference is evaluated first at the model parameters and then at
the parameters of the orbit. The trial radius and the energy displacement
affect only the large radius.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Cascade.Wiring (external)
open Damping.Waits

def tight (C H B : ℝ) : ℝ := 1 + C * budget H B
def enlarged (c d L : ℝ) : ℝ := c + 2*d + 2*L

theorem one_le_tight {C H B : ℝ} (hC : 0 < C) (hH : 1 ≤ H) (hB : 0 ≤ B) :
    1 ≤ tight C H B :=
  le_add_of_nonneg_right (mul_nonneg hC.le (budget_pos hH hB).le)

theorem le_enlarged {c d L : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L) :
    c ≤ enlarged c d L := by unfold enlarged; linarith

variable {K : Type} {S : K → Type} [∀ k, Fintype (S k)] {M N : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k}
    {α c d L V : ℝ} {w r : Fin M → ℤ → ℝ}
    {Y Y₀ Z Z₀ : m.States S}

/-- Incoming and outgoing readings have their own parameters. -/
abbrev Parameters (m : Layout K (Fin M)) (E : Type) := ∀ e, Times m e → E

abbrev Reference (m : Layout K (Fin M)) (S : K → Type) (E : Type) :=
  ∀ e, Times m e → E → Space (S (m.kind e))

variable {E : Type} [PseudoMetricSpace E] {P : Reference m S E} {q q₀ : Parameters m E}

def evaluate (P : Reference m S E) (q : Parameters m E) : m.States S :=
  fun e i => P e i (q e i)

/-- On a return the external derivative carries an additional exponential factor. -/
def Regular (P : Reference m S E) (I : ∀ k, S k) (α L : ℝ) (Q : Set E) : Prop :=
  ∀ e (i : Times m e) j, ∀ x ∈ Q, ∀ y ∈ Q,
    ‖P e i x j - P e i y j‖ ≤
      Profile.weight α (external I (m.kind e)) i.val j * L * dist x y

omit [∀ k, Fintype (S k)] in
theorem Regular.shift {Q : Set E} (h : Regular P I α L Q) (hL : 0 ≤ L)
    (hq : ∀ e i, q e i ∈ Q) (hq₀ : ∀ e i, q₀ e i ∈ Q)
    (hd : ∀ e i, dist (q₀ e i) (q e i) ≤ w e i.val * V) :
    NodeBound m I α w (evaluate P q₀ - evaluate P q) (L*V) := by
  intro e i j
  have hs := (Profile.weight_pos α (external I (m.kind e)) i.val j).le
  exact (h e i j _ (hq₀ e i) _ (hq e i)).trans
    ((mul_le_mul_of_nonneg_left (hd e i) (mul_nonneg hs hL)).trans_eq (by unfold width; ring))

omit [∀ k, Fintype (S k)] in
theorem enlarge (hy : NodeBound m I α w (Y - Y₀) d)
    (hz : NodeBound m I α r (Y₀ - Z₀) c) (hp : NodeBound m I α w (Z₀ - Z) L)
    (hw : ∀ e (i : Times m e), w e i.val ≤ 2 * r e i.val)
    (hd : 0 ≤ d) (hL : 0 ≤ L) :
    NodeBound m I α r (Y - Z) (enlarged c d L) := by
  intro e i j
  have hw' : width m I α w e i.val j ≤ 2 * width m I α r e i.val j := by
    unfold width
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw e i) (Profile.weight_pos _ _ _ _).le
  rw [show Y-Z = (Y-Y₀) + (Y₀-Z₀) + (Z₀-Z) by abel]
  simp only [Pi.add_apply]
  refine ((norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add ((hy e i j).trans
      (mul_le_mul_of_nonneg_right hw' hd)) (hz e i j)))
    ((hp e i j).trans (mul_le_mul_of_nonneg_right hw' hL)))).trans_eq ?_
  unfold enlarged
  ring

variable {a R : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ} {κ : ℕ}
    {n : Layout K (Fin (M+1))} {b : SwitchBox n I N}

theorem time_le (hm : Weights.StageWeight.Fits n (edgeSteps S₀ H₀ p))
    (e : Fin (M+1)) (i : Times n e) :
    node n e i.val ≤ middle S₀ H₀ p (M+1) := by
  apply le_trans _ (middle_mono S₀ H₀ p (show e.val+1 ≤ M+1 from e.isLt))
  change node n e i.val ≤ Weights.StageWeight.mark (edgeSteps S₀ H₀ p) (e.val+1)
  rw [← hm.node_last_eq e]
  have hi : i.val ≤ (n.right e : ℤ) + 1 := i.property.2
  unfold node
  omega

omit [∀ k, Fintype (S k)] in
/-- Step 6 before the improvement. This uses the fixed point's
membership in the trial set and the chronological weight comparison. -/
theorem trial (h : Ready a R b.α U S₀ H₀ κ)
    (hm : Weights.StageWeight.Fits n (edgeSteps S₀ H₀ p))
    (hw : b.w = fun e i => weight a R b.α U S₀ H₀ p κ M (node n e i))
    (t : b.box) (hd : 0 ≤ b.radius) (hL : 0 ≤ L) (hV : 0 ≤ V)
    {Q : Set E} {P : Reference n S E} {q q₀ : Parameters n E}
    (hr : Regular P I b.α L Q) (hq : ∀ e i, q e i ∈ Q) (hq₀ : ∀ e i, q₀ e i ∈ Q)
    (hshift : ∀ e i, dist (q₀ e i) (q e i) ≤ b.w e i.val * V)
    (hy : NodeBound n I b.α (fun e i => radius a R U S₀ H₀ p (node n e i))
      (b.Y₀ - evaluate P q₀) c) :
    NodeBound n I b.α (fun e i => radius a R U S₀ H₀ p (node n e i))
      (t.val.1 - evaluate P q) (enlarged c b.radius (L*V)) :=
  enlarge t.property.1 hy (hr.shift hL hq hq₀ hshift)
    (fun e i => by rw [hw]; exact h.weight_le (time_le hm e i)) hd (mul_nonneg hL hV)

end Kirchhoff.Unified.Stage.Bootstrap
