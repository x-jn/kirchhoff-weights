module

public import Unified.SelectChain
public import Weights.FactorsFamily

@[expose] public section

/-!
# Applying the selector estimates to an already chosen array

The frame and inverse construction may have used the array already.
The same nominal frequencies, periods and cuts give the two physical
models. The robust trace rate may be decreased before fixing the band.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Filter Topology Set Metric
open Weights.CutReference (MovingMarks Four Room)
open Weights.Coupled Weights.Phase

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
    {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}
    {Q : Set Physical} {Y : Set ℝ} {F : (M.B 0).Family}
    {m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T} {X : Four m P}
    {δ A lo hi μ : ℝ} {K p : ℕ} [NeZero p] {z : Param p}

theorem choice_of_array (H : Room X δ A) (B : CutBox P M.V lo hi)
    (L : LongFamily M F Q Y) (hY : Icc lo hi ⊆ Y) (hd : Icc lo hi ⊆ closedBall 1 δ)
    (hK : 1 ≤ K) (hz : Chosen (piecesOf P) (dilation ε) 1 (18/5) lo hi K z)
    (hr : PreparationRate (itinerary P (factors z)) μ) :
    ChainChoice P X F Q lo hi μ K z := by
  have hv := hY (Ioo_subset_Icc_self hz.ratio)
  have hχ (j : ℕ) : χ z j ∈ Ioo lo hi := hz.box_mem _
  have hx (j : ℕ) := hY (Ioo_subset_Icc_self (hχ j))
  have hp := prepared hz
  refine ⟨hz,Weights.Coupled.periodic z,hz.ratio,?_,hz.tests.1,?_,?_,hp,?_,?_,hr,
    supports hp hK (reference_both H hz B hd)⟩
  · intro l
    have hg := hz.box_mem (Fin.ofNat p l, .G)
    rw [common_ratio] at hg
    exact ⟨hχ l,hg,by simpa only [div_one] using hz.quotient l⟩
  · exact fun i s hs => (hp.returns i s hs).nonresonance
  · intro i j hj x v hs
    refine (hz.tests.2 () i j hj).2 x v ?_
    rw [localFreq,inv_mul_eq_div]
    exact hs
  · exact fun _ hq j => L.curve hq hv j (hx j)
  · exact fun j => congrArg Weights.Old.mean (L.piece_curve P hv j (hx j))

theorem choices_before_width (H : Room X δ A) (B : CutBox P M.V lo hi)
    (L : LongFamily M F Q Y) (hY : Icc lo hi ⊆ Y) (hd : Icc lo hi ⊆ closedBall 1 δ) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ (K p : ℕ) [NeZero p], 1 ≤ K → ∀ z : Param p,
      Chosen (piecesOf P) (dilation ε) 1 (18/5) lo hi K z → ChainChoice P X F Q lo hi ν K z := by
  have ha := zero_lt_one.trans D.choices.grows
  filter_upwards [B.uniform_preparation ha M.continuous M.duration M.pos]
    with ν hν K p hp hK z hz
  exact choice_of_array H B L hY hd hK hz (fun i j hj => (hν p K z hz i j hj).1)

end Kirchhoff.Unified.Select
