module

public import Unified.FactorsIncoming
public import Weights.FactorsOperators

@[expose] public section

/-!
# Coefficients used by the chronological cells

Both cells use the very same family of periods as the old-mode
argument, down to the choice of target coordinates. The identities
are pointwise in the physical pair, the active frequencies and the
spectator frequency.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Modal Modal.Mark Directions Weights Weights.Coupled BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}
    {p : Cut.Base ι} {x : Cut.Base ι → ℤ →ᵇ Coords r}

/-- The source and target arc families in chronological time. The
indices of the source arcs run in reverse order, as they are measured
by distance to the flight. -/
theorem cells_of_orbit (hx : b.Orbit p (x p)) (l u : Cut.Base ι → Coords r) (ρ : ℝ) :
    let F := outCell b x l p.2 ρ
    let G := inCell b x u p.2 ρ
    let W := fun n => ofPairOp ((Old.cutPeriod b (Cut.tag n) (p,x p n)).U ρ)
    (∀ n, F.arc n p.1 = W (-((n+1 : ℕ):ℤ))) ∧
    F.flight p.1 = W 0 ∧ G.flight p.1 = W 0 ∧
    ∀ n, G.arc n p.1 = W ((n:ℤ)+1) := by
  intro F G W
  have hf := matrixStep_period hx 0 ρ
  refine ⟨fun n => ?_,hf,hf,fun n => ?_⟩
  · have hn := matrixStep_period hx (-((n+1 : ℕ):ℤ)) ρ
    unfold matrixStep at hn
    rw [Cut.tag_left (show -((n+1 : ℕ):ℤ) < 0 by omega)] at hn
    dsimp only [W]
    rw [Cut.tag_left (show -((n+1 : ℕ):ℤ) < 0 by omega)]
    exact hn
  · have hn := matrixStep_period hx ((n:ℤ)+1) ρ
    unfold matrixStep at hn
    rw [Cut.tag_right (show 0 < (n:ℤ)+1 by omega)] at hn
    dsimp only [W]
    rw [Cut.tag_right (show 0 < (n:ℤ)+1 by omega)]
    exact hn

open Cascade.MarkTemplates
open CutReference (MovingMarks nominalRates)

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {s : Fin 4} {w : MovingMarks.Base s}

theorem cells_of_marks (hi : m.Identified (P s) (nominalRates a f g s) w)
    (hl : (P s).b.Fixed 0 w (m.left (P s) (nominalRates a f g s) w))
    (hu : (P s).b.Fixed 2 w (m.right (P s) (nominalRates a f g s) w))
    (v : MovingMarks.Base s → ℤ →ᵇ CutAssembly.Chart s) (ρ : ℝ) :
    let h := nominalRates a f g s
    let F := outCell (P s).b v (m.left (P s) h) w.2 ρ
    let G := inCell (P s).b v (m.right (P s) h) w.2 ρ
    F.period w.1 = ofPairOp ((nativePeriod m P s false w).U ρ) ∧
    G.period w.1 = ofPairOp ((nativePeriod m P s true w).U ρ) :=
  nativeMatrix_period (P := P) hi hl hu ρ

end Kirchhoff.Unified.Select
