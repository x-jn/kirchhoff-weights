module

public import Unified.SelectIncoming
public import Unified.SelectBudget
public import Weights.FactorsRate
public import Weights.FactorsResult

@[expose] public section

/-!
# The same factor arrays and the same continued cuts

The common radius for the four charts and the factor interval precede
the width and period. Every successful frequency choice in that interval
supports the selection algorithm. In particular the choices already
used for the signed inverse and the long-mark identity can be kept.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Cascade.MarkTemplates Filter Topology Set Metric
open Weights.CutReference (MovingMarks Four)
open Weights.Coupled Weights.Phase

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}

/-- The factor lemma, growth margin and selector inputs on one
chosen array. No choice of a second itinerary is made here. -/
def ChainChoice (P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T)
    {m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T} (X : Four m P)
    (F : (M.B 0).Family) (Q : Set Physical) (lo hi μ : ℝ) (K : ℕ)
    {p : ℕ} [NeZero p] (z : Param p) : Prop :=
  let a := dilation ε
  let b := factors z
  let A := Ω a 1 (18/5) b
  let r := itinerary P b
  Chosen (piecesOf P) a 1 (18/5) lo hi K z ∧
  Function.Periodic (χ z) p ∧ Real.exp (z none) ∈ Ioo lo hi ∧
  (∀ l, χ z l ∈ Ioo lo hi ∧ Real.exp (z none) * χ z l ∈ Ioo lo hi ∧
    A (l,.G) / A (l,.F) = Real.exp (z none) * (18/5)) ∧
  (∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j → η * A i ≤ |A i - A j|) ∧
  (∀ i s, s/2 ∈ bands K i → ∀ q : ℚ,
    Elliptic.tr (r.U i (halfMark s)) ≠ 2 * Real.cos (Real.pi * q)) ∧
  (∀ i m, m ∈ bands K i → ∀ x v,
    BoundStates.Solves (Weights.Coupled.path P b m).c (A i / a^(m/4)) x v →
    Tendsto (fun t => (x t,v t)) atBot (𝓝 0) →
    Tendsto (fun t => (x t,v t)) atTop (𝓝 0) → ∀ t, x t = 0 ∧ v t = 0) ∧
  PassiveRoute.Prepared r K ∧
  (∀ q ∈ Q, ∀ j, (longPeriod F q z j).curve =
    (common F q (Real.exp (z none))).curve) ∧
  (∀ j, let e := Weights.Coupled.path P b (4*j)
    (Weights.Old.Period.ofPhysical e.P e.S).meanValue =
      (common F anchor (Real.exp (z none))).meanValue) ∧
  PreparationRate r μ ∧
  ∃ h : Levels, Supports r K (models X) (targetModels X) (1/2000,1001/2000) a 1 (18/5) b h

variable {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}
    {m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T} {X : Four m P}
    {F : (M.B 0).Family} {Q : Set Physical} {lo hi μ : ℝ} {K p : ℕ} [NeZero p] {z : Param p}

theorem ChainChoice.chosen (h : ChainChoice P X F Q lo hi μ K z) :
    Chosen (piecesOf P) (dilation ε) 1 (18/5) lo hi K z := h.1

theorem ChainChoice.ready (h : ChainChoice P X F Q lo hi μ K z) :
    let r := itinerary P (factors z)
    PreparationRate r μ ∧
    ∃ b : Levels, Supports r K (models X) (targetModels X) (1/2000,1001/2000)
      (dilation ε) 1 (18/5) (factors z) b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hs⟩ := h
  exact hs

end Kirchhoff.Unified.Select
