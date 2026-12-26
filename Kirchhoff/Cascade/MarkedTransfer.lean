module

public import Kirchhoff.Cascade.MarkedSelection
public import Kirchhoff.Cascade.MarkedDiagonal
public import Kirchhoff.Cascade.ModalTransfer

@[expose] public section

/-!
# Identifying an external block with the period in the waiting rule

The active orbit has the clock of the marked pair. A section on either
incident edge may use a different clock and signed representatives of
the same modal pairs. These choices leave the actual transfer on the
external pair unchanged.
-/

noncomputable section

namespace Kirchhoff.Cascade.MarkTemplates

open Factors Modal PassiveRoute Directions

variable {a f g β : ℝ} {p : ℕ} [NeZero p] {b : Values p} {y : Key → Pair} {T : Key → ℝ}

theorem physical_mark (ha : 0 < a) (i : Label) (m : ℕ)
    {v : Fin 2 → ℝ} (hv : ∀ j, v j ^ 2 = 1) (hT : 0 ≤ T (atMark a f g b m)) :
    let k := atMark a f g b m
    physicalPeriods a f g b (coeffAt β a f g b y) (physicalDuration a f g b T) i m =
      ofPairOp (passiveTransfer β k.2 (reflectPairs v (y k)) (localFreq a f g b m i) (T k)) := by
  intro k
  rw [passiveTransfer_reflect hv]
  let d := a ^ (m/4)
  have ht : 0 ≤ T k / d := div_nonneg hT (pow_pos ha _).le
  change periodOp (profile β (markFreq a f g b m) (y k)) (T k / d) (Ω a f g b i) =
    ofPairOp (passiveTransfer β (d⁻¹ • markFreq a f g b m) (y k) (d⁻¹ * Ω a f g b i) (T k))
  rw [passiveTransfer_dilate, inv_mul_eq_div, PassiveTransfer.passiveTransfer_profile,
    euclidean_eq_periodOp (profile_continuous _ _ _) ht]


open Modal.Mark

/-- On an unmarked exterior label the section derivative is the very
same transfer as in the passive product, with the same full period. -/
theorem physical_mark_block {κ : Type*} [DecidableEq κ] {r : Fin 2}
    (B : Branch r r) (j : Fin 2 ↪ κ) (q : Params r)
    (H : κ → ℝ) (d : ℝ) (s : {i // i ≠ r}) (l : {i // i ≠ j r})
    (hl : l ≠ unmarkedEmbedding j r s) (ha : 0 < a) (i : Label) (m : ℕ)
    {v : Fin 2 → ℝ} (hv : ∀ t, v t ^ 2 = 1) (hT : 0 ≤ T (atMark a f g b m))
    (hβ : q.1.1.1 = β) (hω : q.1.2 = (atMark a f g b m).2)
    (hx : start q = reflectPairs v (y (atMark a f g b m)))
    (ht : B.time q = T (atMark a f g b m)) (hρ : H l.val / d = localFreq a f g b m i) :
    physicalPeriods a f g b (coeffAt β a f g b y) (physicalDuration a f g b T) i m =
      ofPairOp (B.modalBlock j q H d s l) := by
  rw [Branch.modalBlock, ite_eq_right hl, hβ, hω, hx, ht, hρ]
  exact physical_mark ha i m hv hT

end Kirchhoff.Cascade.MarkTemplates
