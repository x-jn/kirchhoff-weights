module

public import Weights.FactorsCompatible
public import Weights.FactorsJoint
public import Weights.FactorsRate
public import Weights.InverseFamily

@[expose] public section

/-!
# One family of frequency boxes, moving cuts and long periods

The radius of the four moving cuts may be prescribed first. A
smaller common box, a uniform period bound, and a positive rate are
then fixed before the width. The same array supplies the active
inverse data and the periods of both incident long waits.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Set Metric Filter Topology
open CutReference (MovingMarks rates)

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
    {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}

set_option maxRecDepth 4096 in
theorem prepared_family (ht : NominalTests M P) (hf : ∀ r, (P r).b.frame = CutFrame.frame r)
    (m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T) {δ : ℝ} (hd : 0 < δ) :
    ∃ F : (M.B 0).Family, ∃ r C d B μ lo hi : ℝ,
      0 < r ∧ r < δ/2 ∧ 1 < C ∧ 0 < μ ∧ μ < δ ∧
      LongFamily M F (closedBall anchor r) (closedBall 1 r) ∧
      Matches M F m (closedBall anchor r) (closedBall 1 r) ∧
      CutAssembly.Bounds P d B ∧ CutBox P M.V lo hi ∧ Icc lo hi ⊆ closedBall 1 r ∧
      ∀ K p : ℕ, ∀ [NeZero p], 2*K+6 < p → ∃ z : Param p,
        let a := dilation ε
        let b := factors z
        let Q := closedBall anchor r
        let R := reference F Q a z
        let T := itinerary P b
        Chosen (piecesOf P) a 1 (18/5) lo hi K z ∧
        R.Regular C ∧ PassiveRoute.Prepared T K ∧
        (∀ q : Q, ∀ j, let t := Profile.factors b j
          nativePeriod m P 0 false (q.val,rates a 1 (18/5) 0 t) = R.outOrbit j q ∧
          nativePeriod m P 3 true (q.val,rates a 1 (18/5) 3 t) = R.inOrbit j q) ∧
        (∀ i s, s/2 ∈ bands K i → preparationMark i (halfMark s) →
          Real.exp (4*μ) < |T.multiplier i s|) ∧
        ∀ ν : ℝ, 0 < ν → ν ≤ μ → CutAssembly.selectedFamily P M.B d B ν b hf := by
  obtain ⟨F,r,hr,_,hX,L,hM⟩ := compatible_family M m
    (closedBall_mem_nhds anchor (half_pos hd)) (ball_mem_nhds 1 (half_pos hd))
  have hlt : r < δ/2 := by
    have h : 1+r ∈ closedBall (1:ℝ) r := by
      rw [mem_closedBall,Real.dist_eq,add_sub_cancel_left,abs_of_pos hr]
    simpa only [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hr] using hX h
  obtain ⟨d,B,ν,lo,hi,hb,hν,hbox,hx,hs⟩ := Inverse.active_box hf ht L.factors
  have ha := zero_lt_one.trans D.choices.grows
  obtain ⟨C,hC,hR⟩ := ((eventually_gt_atTop (1:ℝ)).and (L.regular ha)).exists
  obtain ⟨μ,⟨hμ,hμ'⟩,hg⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min hd hν))).and
      (hbox.uniform_preparation ha M.continuous M.duration M.pos)).exists
  obtain ⟨hd',hν'⟩ := lt_min_iff.mp hμ'
  refine ⟨F,r,C,d,B,μ,lo,hi,hr,hlt,hC,hμ,hd',L,hM,hb,hbox,hx,?_⟩
  intro K p hp hsize
  obtain ⟨z,H⟩ := chain_select hbox hsize
  have hv := hx (Ioo_subset_Icc_self H.ratio)
  have hj (j : ℕ) : χ z j ∈ closedBall 1 r :=
    hx (Ioo_subset_Icc_self (H.box_mem (slot p (j,.F))))
  exact ⟨z,H,hR p z hv hj,prepared H,hM.both P L hv hj,
    fun i s hh hm => (hg p K z H i _ hm).2 s hh rfl,
    fun v hv' hle => hs K p z H v hv' (hle.trans hν'.le)⟩

end Kirchhoff.Weights.Coupled
