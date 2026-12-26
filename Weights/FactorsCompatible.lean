module

public import Weights.FactorsMoving

@[expose] public section

/-!
# Choosing both physical neighborhoods before the band width

The requested common chart can be restricted to any two previously
specified neighborhoods. The choice is independent of the period of
the factors and of the lower cutoff for the final physical scale.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Cascade.MarkTemplates Filter Topology Set Metric
open CutReference (MovingMarks)

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
    {Q Q' : Set Physical} {X X' : Set ℝ} {F : (M.B 0).Family}
    {m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T}

theorem LongFamily.shrink (H : LongFamily M F Q X)
    (hq : Q' ∈ 𝓝 anchor) (hx : X' ∈ 𝓝 (1:ℝ)) (hc : IsCompact Q') (hc' : IsCompact X')
    (hQ : Q' ⊆ Q) (hX : X' ⊆ X) : LongFamily M F Q' X' :=
  ⟨hq,hx,hc,hc',fun q h => H.positive q (hQ h),fun d h => H.pos d (hX h),
    fun v hv d hd => H.original v (hX hv) d (hX hd),
    fun q h v hv d hd => H.scale q (hQ h) v (hX hv) d (hX hd)⟩

theorem Matches.mono (h : Matches M F m Q X) (hQ : Q' ⊆ Q) (hX : X' ⊆ X) :
    Matches M F m Q' X' :=
  fun q hq v hv d hd => h q (hQ hq) v (hX hv) d (hX hd)

theorem compatible_family (M : Marks w ε D.endpoints)
    (m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T)
    (hq : Q ∈ 𝓝 anchor) (hx : X ∈ 𝓝 (1:ℝ)) :
    ∃ F : (M.B 0).Family, ∃ r : ℝ, 0 < r ∧ closedBall anchor r ⊆ Q ∧ closedBall 1 r ⊆ X ∧
      LongFamily M F (closedBall anchor r) (closedBall 1 r) ∧
      Matches M F m (closedBall anchor r) (closedBall 1 r) := by
  obtain ⟨F,_,_,h⟩ := long_family M
  obtain ⟨s,hs,_,_,hL,hM⟩ := h.match_box m
  obtain ⟨a,ha,hQ⟩ := nhds_basis_closedBall.mem_iff.mp hq
  obtain ⟨b,hb,hX⟩ := nhds_basis_closedBall.mem_iff.mp hx
  let r := min s (min a b)
  have hr : 0 < r := lt_min hs (lt_min ha hb)
  have h₁ : r ≤ s := min_le_left _ _
  have h₂ : r ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : r ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨F,r,hr,(closedBall_subset_closedBall h₂).trans hQ,
    (closedBall_subset_closedBall h₃).trans hX,?_,?_⟩
  · exact hL.shrink (closedBall_mem_nhds _ hr) (closedBall_mem_nhds _ hr)
      (isCompact_closedBall ..) (isCompact_closedBall ..)
      (closedBall_subset_closedBall h₁) (closedBall_subset_closedBall h₁)
  · exact hM.mono (closedBall_subset_closedBall h₁) (closedBall_subset_closedBall h₁)

end Kirchhoff.Weights.Coupled
