module

public import Damping.TransferReserves
public import Weights.FactorsChain
public import Weights.PhaseRates

@[expose] public section

/-!
# The reference on the smaller ball used for the trial

A single period constant works for all later widths, factor arrays
and restrictions of the physical parameter ball. In particular the
small radius chosen in the inverse problem need not be known at the
time this constant is selected.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.CutReference (MovingMarks Four Room)
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Weights.Old (Reference EdgeBox)
open Damping.Transfer.Modal (markAt Calibrated)
open Set Metric Filter

structure Guidance {p : ℕ} [NeZero p] {a f g β E : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {v : Key → MarkTemplates.Pair} {d : Key → ℝ}
    {n : MovingMarks β E B V v d} {P : CutAssembly.System a f g β E v d}
    {Q : Set (ℝ × ℝ)} (X : Four n P) (b : Values p) (P₀ : Reference Q)
    (δ D Y μ : ℝ) (K : ℕ) : Prop where
  room : Room X δ D
  inside : Q ⊆ closedBall (β,E) δ
  factors : ∀ j, Profile.factors b j ∈ closedBall 1 δ
  edges : ∀ k, EdgeBox X k δ Y
  ends : ∀ w : Q, ∀ j, markAt n P 0 (Profile.factors b j) false w = P₀.outOrbit j w ∧
      markAt n P 3 (Profile.factors b j) true w = P₀.inOrbit j w
  regular : P₀.Regular Y
  route : Prepared (itinerary P b) K
  rate : PreparationRate (itinerary P b) μ

open Kirchhoff.Slow Kirchhoff.Slow.Chain Kirchhoff.Slow.Chain.Pattern
open Kirchhoff.Certificate.Symbolic

variable {w : AllRows} {ε : ℝ} {D₀ : Paired w ε} {M : Marks w ε D₀.endpoints}
    {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}
    {m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T} {X : Four m P}
    {F : (M.B 0).Family} {lo hi r δ D : ℝ}

theorem selected_guides {C T J : ℝ}
    (hc : Calibrated X δ D C T J) (hδ : r ≤ δ)
    (hy : Icc lo hi ⊆ closedBall 1 r)
    (hL : LongFamily M F (closedBall anchor r) (closedBall 1 r))
    (hF : Matches M F m (closedBall anchor r) (closedBall 1 r)) :
    ∀ᶠ Y : ℝ in atTop,
      (∀ᶠ N : ℝ in atTop, Transfer.Constants C T (C⁻¹*δ/2) J Y N ∧ N⁻¹ ≤ δ) ∧
      ∀ (K : ℕ) (μ : ℝ) (p : ℕ) [NeZero p], ∀ z : Param p,
      Chosen (piecesOf P) (dilation ε) 1 (18/5) lo hi K z →
      PreparationRate (itinerary P (factors z)) μ →
      ∀ ν ≤ r, Guidance X (factors z) (reference F (closedBall anchor ν) (dilation ε) z)
        δ D Y μ K := by
  have ha := zero_lt_one.trans D₀.choices.grows
  filter_upwards [hc.reference_constants ha hL] with Y hY
  refine ⟨hY.2.2,?_⟩
  intro K μ p hp z h hrate ν hν
  have h₀ := hy (Ioo_subset_Icc_self h.ratio)
  have hj (j : ℕ) : χ z j ∈ closedBall 1 r :=
    hy (Ioo_subset_Icc_self (h.box_mem _))
  have hs : closedBall anchor ν ⊆ closedBall anchor r := closedBall_subset_closedBall hν
  refine ⟨hc.room,closedBall_subset_closedBall (hν.trans hδ),?_,hY.1,?_,
    hY.2.1 _ hs p z h₀ hj,Kirchhoff.Weights.Coupled.prepared h,hrate⟩
  · intro j
    rw [mem_closedBall,dist_pi_le_iff hc.room.positive.le]
    intro i
    exact (mem_closedBall.mp
      (hy (quad_mem (b := factors z) (fun t => Ioo_subset_Icc_self (h.box_mem t)) j i))).trans hδ
  · intro q j
    exact hF.both P hL h₀ hj ⟨q.val,hs q.property⟩ j

end Damping.Sparse
