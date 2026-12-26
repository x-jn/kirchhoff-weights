module

public import Weights.FactorsVariation
public import Weights.FactorsNative
public import Weights.OldCutPeriod

@[expose] public section

/-!
# Physical transfer of the actual period on every branch

This is the same coefficient, measured over the same duration, as in
the old mode estimates. Only the norm on the two-dimensional phase
space changes. The identities hold before taking any tail limit.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.MarkTemplates Modal Modal.Mark BoundedContinuousFunction Directions
open CutReference (MovingMarks nominalRates)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}
    {p : Cut.Base ι} {z : Params r} {j : Fin 3}

theorem cutTransfer_period (hz : z ∈ b.source j) (ρ : ℝ) :
    cutTransfer b j (z,ρ) = ofPairOp ((Old.cutPeriod b j z).U ρ) := by
  fin_cases j
  · exact congrArg ofPairOp (Old.modal_U z.1.1.1 z.1.2 (start z) ρ hz.2.le).symm
  · exact congrArg ofPairOp (Old.modal_U z.1.1.1 z.1.2 (start z) ρ hz.2.le).symm
  · exact congrArg ofPairOp (Old.modal_U z.1.1.1 z.1.2 (start (b.target z)) ρ hz.2.le).symm

theorem cutStep_period (hz : z ∈ b.source j) (ρ : ℝ) :
    cutStep b j (z,ρ) =
      ((Old.cutPeriod b j z).duration,ofPairOp ((Old.cutPeriod b j z).U ρ)) := by
  refine Prod.ext ?_ (cutTransfer_period hz ρ)
  fin_cases j <;> rfl

theorem matrixStep_period {x : Cut.Base ι → ℤ →ᵇ Coords r}
    (hx : b.Orbit p (x p)) (n : ℤ) (ρ : ℝ) :
    matrixStep b x n (p,ρ) = ofPairOp ((Old.cutPeriod b (Cut.tag n) (p,x p n)).U ρ) :=
  cutTransfer_period (hx.mem n) ρ

section

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {s : Fin 4} {w : MovingMarks.Base s}

theorem nativeMatrix_period (hi : m.Identified (P s) (nominalRates a f g s) w)
    (hl : (P s).b.Fixed 0 w (m.left (P s) (nominalRates a f g s) w))
    (hu : (P s).b.Fixed 2 w (m.right (P s) (nominalRates a f g s) w)) (ρ : ℝ) :
    let h := nominalRates a f g s
    nativeMatrix (P s).b 0 (m.left (P s) h) (w,ρ) =
        ofPairOp ((nativePeriod m P s false w).U ρ) ∧
    nativeMatrix (P s).b 2 (m.right (P s) h) (w,ρ) =
        ofPairOp ((nativePeriod m P s true w).U ρ) := by
  intro h
  have he : Old.cutPeriod (P s).b 0 (w,m.left (P s) h w) = nativePeriod m P s false w ∧
      Old.cutPeriod (P s).b 2 (w,m.right (P s) h w) = nativePeriod m P s true w :=
    nativePeriod_fixed (P := P) hi
  rw [← he.1,← he.2]
  exact ⟨cutTransfer_period hl.mem ρ,cutTransfer_period hu.mem ρ⟩

end

end Kirchhoff.Weights.Coupled
