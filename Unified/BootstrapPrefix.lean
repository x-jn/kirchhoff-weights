module

public import Unified.BootstrapEstimate

@[expose] public section

/-!
# A model consisting of an old solution and a new ideal edge

Restriction to the old edges preserves the chronological radii exactly,
including both endpoint readings. The last edge has no model error.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Damping.Waits

variable {K : Type} {S : K → Type} {M : ℕ} {I : ∀ k, S k}
    {a R α c : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ}
    {kind : Fin (M+1) → K} {E : Type}

abbrev prior (kind : Fin (M+1) → K) (S₀ H₀ : ℕ → ℝ) (p : ℕ → ℕ) :=
  layout (fun e : Fin M => kind e.castSucc) S₀ H₀ p

abbrev old (Y : (layout kind S₀ H₀ p).States S) :
    (prior kind S₀ H₀ p).States S :=
  fun e => Y e.castSucc

theorem old_node (e : Fin M) (i : ℤ) :
    node (prior kind S₀ H₀ p) e i = node (layout kind S₀ H₀ p) e.castSucc i := by
  rw [node,node,(layout_fits _ S₀ H₀ p).start_eq,(layout_fits _ S₀ H₀ p).start_eq]
  rfl

variable {Y : (layout kind S₀ H₀ p).States S}
    {P : Reference (layout kind S₀ H₀ p) S E} {q : Parameters (layout kind S₀ H₀ p) E}

/-- On the old edges this is just (S1) with the old parameters. -/
def Prefix (I : ∀ k, S k) (a R α c : ℝ) (U : ℕ → ℝ)
    (Y : (layout kind S₀ H₀ p).States S)
    (P : Reference (layout kind S₀ H₀ p) S E) (q : Parameters (layout kind S₀ H₀ p) E) : Prop :=
  NodeBound (prior kind S₀ H₀ p) I α (pureWeight (prior kind S₀ H₀ p) a R U S₀ H₀ p)
    (old Y - old (evaluate P q)) c ∧
  Y (Fin.last M) = evaluate P q (Fin.last M)

theorem Prefix.model (hy : Prefix I a R α c U Y P q) (h : Schedule a R U S₀ H₀)
    (hc : 0 ≤ c) :
    NodeBound (layout kind S₀ H₀ p) I α (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p)
      (Y - evaluate P q) c := by
  intro e
  induction e using Fin.lastCases with
  | last =>
    intro i j
    rw [Pi.sub_apply,hy.2,sub_self]
    simp only [Pi.zero_apply,norm_zero]
    exact mul_nonneg (mul_nonneg (h.radius_pos ..).le (Profile.weight_pos ..).le) hc
  | cast e =>
    intro i j
    have hb := hy.1 e i j
    unfold width pureWeight at hb
    rw [old_node] at hb
    exact hb

theorem old_join (hj : Joined (prior kind S₀ H₀ p) I (old Y))
    (e f : Fin (M+1)) (hef : f.val = e.val+1) (hf : f.val+1 < M+1) :
    Y e (last _ _) (I (kind e)) = Y f (first _ _) (I (kind f)) :=
  hj ⟨e.val,by omega⟩ ⟨f.val,by omega⟩ hef

end Kirchhoff.Unified.Stage.Bootstrap
