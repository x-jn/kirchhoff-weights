module

public import Weights.InverseUpdate
public import Weights.InverseSource
public import Weights.InverseEndpoints

@[expose] public section

/-!
# The active radius and the a priori improvement

B bounds the physical comparison terms after division by their local
scales. It may depend on the already fixed energy tolerance and the
bound on the old orbit. Choose the active radius before requiring the
linearization error δ to be small. There are no factors depending on
the number of steps in this estimate.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)

def budget (H B : ℝ) := (2*H+1)*B + 1
def activeRadius (C H B : ℝ) := C * budget H B + B
def threshold (H D : ℝ) := 1 / ((1 + 2*H)*D)

variable {H B C δ D : ℝ}

theorem budget_pos (hH : 1 ≤ H) (hB : 0 ≤ B) : 0 < budget H B := by
  have := zero_le_one.trans hH
  unfold budget
  positivity

theorem budget_ge (hH : 1 ≤ H) (hB : 0 ≤ B) : B ≤ budget H B := by
  unfold budget
  nlinarith

theorem activeRadius_pos (hC : 0 < C) (hH : 1 ≤ H) (hB : 0 ≤ B) :
    0 < activeRadius C H B :=
  add_pos_of_pos_of_nonneg (mul_pos hC (budget_pos hH hB)) hB

theorem threshold_pos (hH : 1 ≤ H) (hD : 0 < D) : 0 < threshold H D := by
  have := zero_le_one.trans hH
  unfold threshold
  positivity

theorem source_le_budget (hH : 1 ≤ H) (hD : 0 < D) (hδ : δ ≤ threshold H D) :
    sourceConstant H B δ D ≤ budget H B := by
  have hpos : 0 < (1+2*H)*D := mul_pos (by linarith) hD
  rw [threshold,le_div_iff₀ hpos] at hδ
  unfold sourceConstant budget
  exact add_le_add le_rfl ((show (1+2*H)*δ*D = δ*((1+2*H)*D) by ring).trans_le hδ)

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)] {M : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k} {A : ∀ k, ℤ → Operator (S k)}
    {P Q : Periods S} {w : Fin M → ℤ → ℝ} {a α κ : ℝ}
    {W : Type} [TopologicalSpace W]
    {T : W → Bands m S} {Y G X : W → m.States S} {Y₀ : m.States S}

/-- The active map takes its own trial radius to itself. -/
theorem BandEstimate.closed_update (hs : BandEstimate m I A P Q a α κ C)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hw : ItineraryWeight m w (Real.exp α) (a * Real.exp α))
    (hα : 0 ≤ α) (hH : 1 ≤ H) (hB : 0 ≤ B) (hD : 0 < D)
    (hradius : C * budget H B ≤ D)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ threshold H D)
    (ht : Continuous T) (hy : Continuous Y) (hg : Continuous G) (hx : Continuous X)
    (hc : ∀ t, BandsClose m P Q (T t) κ) (hf : ∀ t, FixedEnds m I (T t))
    (hbox : ∀ t, NodeBound m I α w (Y t-Y₀) D)
    (hj : JumpBound m w (modelJump m I Y₀) (budget H B))
    (hd : ∀ t, EndComparisons m I P Q α w (T t) Y₀ (X t) (budget H B))
    (hshot : ∀ t, Shots m I A α w Y₀ (Y t) (G t) H B δ) :
    ∃ Z : W → m.States S, Continuous Z ∧ ∀ t,
      Update m A (Y t) (G t) (Z t) ∧ Joined m I (Z t) ∧
      OnLines m I P Q (T t) (X t) (Z t) ∧ NodeBound m I α w (Z t - Y₀) D ∧
      ∀ U, Update m A (Y t) (G t) U → Joined m I U →
        OnLines m I P Q (T t) (X t) U → U = Z t :=
  hs.update hl hr hw ht hy hg hx hc hf (budget_pos hH hB).le hradius hj
    (fun t => (hd t).bound hl hr hw (hc t) (budget_pos hH hB).le)
    (fun t => (hshot t).bound hH hδ hα hD.le hw (hbox t)
      (source_le_budget hH hD hsmall))

/-- For the a priori estimate use the pure radius as temporal weight
and the local reference as model. D can be any fixed large bound.
Only the threshold on δ below depends on D. -/
theorem BandEstimate.improve (hs : BandEstimate m I A P Q a α κ C)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hw : ItineraryWeight m w (Real.exp α) (a * Real.exp α))
    (hα : 0 ≤ α) (hH : 1 ≤ H) (hB : 0 ≤ B) (hD : 0 < D)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ threshold H D)
    {T : Bands m S} {Y G X : m.States S}
    (hc : BandsClose m P Q T κ) (hf : FixedEnds m I T)
    (ho : Orbit m G Y) (hy : Joined m I Y) (hb : OnLines m I P Q T X Y)
    (hbox : NodeBound m I α w (Y-Y₀) D)
    (hj : JumpBound m w (modelJump m I Y₀) (budget H B))
    (hd : EndComparisons m I P Q α w T Y₀ X (budget H B))
    (hshot : Shots m I A α w Y₀ Y G H B δ) :
    NodeBound m I α w (Y-Y₀) (C * budget H B) :=
  hs.apriori hl hr hw hc hf ho hy hb (budget_pos hH hB).le hj
    (hd.bound hl hr hw hc (budget_pos hH hB).le)
    (hshot.bound hH hδ hα hD.le hw hbox (source_le_budget hH hD hsmall))

end Kirchhoff.Weights.Inverse
