module

public import Weights.PhaseCalendar
public import Weights.PhaseBoundary
public import Weights.PhaseRates

@[expose] public section

/-!
# Old exchange endpoints at a recent removal

The two truncations share the first block after the exchange. We use
the rounded minimum as a common lower bound on the length of that
block. This bound is in the generation of the removed label.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Unified.Stage

variable {r : HalfStay.Route} {i : Label} {a R α μ B c A : ℝ} {K M b d : ℕ}
    {T U : ℕ → Op} {V S H g h : ℕ → ℝ} {e : ℕ → ℕ} {v : Plane}

theorem recent_boundary (hw : Schedule a R V S H) (hα : 0 < α) (hμ : α < 4*μ)
    (hr : PreparationRate r μ) (hl : M/4 ≤ i.1+K+2)
    (hb : removeEdge i+1 < b) (hd : removeEdge i+1 < d)
    (hv : ‖v‖ = 1) (hB : 0 < B) (hc : 0 < c) (hA : 0 ≤ A)
    (hg : ∀ j, 1 ≤ |g j|) (hh : ∀ j, 1 ≤ |h j|)
    (hT : ∀ j, (T j).det = 1) (hU : ∀ j, (U j).det = 1) :
    let s := middle S H e (removeEdge i+1)
    let t := middle S H e b
    let u := middle S H e d
    let w := weight a R α V S H (outgoing S H e) K M
    Tracks r i μ S H e g s t → Tracks r i μ S H e h s u →
    ScaledBound (reverseOp T t) (magnitude (mirror g t)) (t-s) B →
    ScaledBound (reverseOp U u) (magnitude (mirror h u)) (u-s) B →
    Pull (reverseOp T t) (magnitude (mirror g t)) (t-s) v c →
    Pull (reverseOp U u) (magnitude (mirror h u)) (u-s) v c →
    (∀ j, s ≤ j → j < s + minimum S H (removeEdge i+1) → ‖T j - U j‖ ≤ A * w j) →
    ‖futureValue T s t v s - futureValue U s u v s‖ ≤ boundaryCost B c μ α A * w s := by
  intro s t u w ht hu h₁ h₂ h₃ h₄ herr
  have hm : 0 ≤ μ := by linarith
  have hn : minimum S H (removeEdge i+1) ≤ outgoing S H e (removeEdge i+1) :=
    Nat.le_add_right ..
  obtain ⟨ht',ht''⟩ := ht.outgoing hr hm hg (.inl rfl) hb hn
  obtain ⟨hu',hu''⟩ := hu.outgoing hr hm hh (.inl rfl) hd hn
  have hs := (middle_strict S H e hb).le
  have hs' := (middle_strict S H e hd).le
  refine recent_future (n := minimum S H (removeEdge i+1)) hv hm hμ (fun j => hg _) (fun j => hh _) hB hc h₁ h₂ h₃ h₄ hT hU
    (by unfold s t; omega) (by unfold s u; omega) ht'' hu'' hA
    (recent_floor hw hα hμ hl (removal_minimum hw i)) ?_
  intro j hj
  refine (herr _ (Nat.le_add_right s j) (Nat.add_lt_add_left hj _)).trans
    (mul_le_mul_of_nonneg_left ?_ hA)
  simpa only [Nat.add_sub_cancel_left] using
    hw.forward (p := outgoing S H e) hα K M (Nat.le_add_right s j)

end Kirchhoff.Weights.Phase
