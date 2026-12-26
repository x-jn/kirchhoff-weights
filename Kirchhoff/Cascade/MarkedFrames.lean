module

public import Kirchhoff.Cascade.HalfStay
public import Kirchhoff.Cascade.PhysicalRows
public import Kirchhoff.Dynamics.Hyperbolic

@[expose] public section

/-!
# Common frames at marked periods

The frame is chosen as a function of the two-dimensional return itself.
It therefore agrees on a shared internal slot even when the dimensions of
the two full sections differ. The unstable and stable vectors have unit
Euclidean length. The same vectors determine the passive endpoint lines.
-/

noncomputable section

namespace Kirchhoff.Cascade.MarkedFrames

open Filter Module Directions
open UniformInverse (Operator Space)
open scoped Classical Topology

local instance : Fact (finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩

/-- Hyperbolicity in the ordered physical coordinates of the section. -/
def Block (U : PairOp) : Prop := Hyperbolic.Area U ∧ 2 < |Hyperbolic.tr U|

theorem trace_pair (U : PairOp) :
    Elliptic.tr (ofPairOp U) = Hyperbolic.tr U := by
  refine (LinearMap.trace_conj' U.toLinearMap asPair.symm.toLinearEquiv).trans ?_
  rw [LinearMap.trace_eq_matrix_trace _ (Basis.finTwoProd ℝ), Matrix.trace_fin_two]
  rfl

theorem wedge_pair (x y : Plane) : Hyperbolic.wedge (asPair x) (asPair y) = wedge x y := by
  rw [wedge_eq, Hyperbolic.wedge, asPair_apply, asPair_apply]
  simp only [mul_comm]

theorem area_iff_det (U : PairOp) : Hyperbolic.Area U ↔ U.det = 1 := by
  constructor
  · intro h
    rw [pair_det, mul_comm (U (0,1)).1]
    exact (h Hyperbolic.e₁ Hyperbolic.e₂).trans Hyperbolic.wedge_basis
  · intro h x y
    have ha := area_map (ofPairOp U) (asPair.symm x) (asPair.symm y)
    change wedge _ _ = _ * wedge _ _ at ha
    rwa [← wedge_pair, ← wedge_pair, ofPairOp_apply, ofPairOp_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      ofPairOp_det, h, one_mul] at ha

variable {U : PairOp}

theorem Block.of_det (hd : (U (1,0)).1 * (U (0,1)).2 - (U (1,0)).2 * (U (0,1)).1 = 1)
    (ht : 2 < |Hyperbolic.tr U|) : Block U := by
  exact ⟨(area_iff_det U).mpr (by rw [pair_det, mul_comm (U (0,1)).1, hd]), ht⟩

theorem Block.det (h : Block U) : (ofPairOp U).det = 1 :=
  (ofPairOp_det U).trans ((area_iff_det U).mp h.1)

theorem Block.hyper (h : Block U) : 2 < |Elliptic.tr (ofPairOp U)| := by
  rw [trace_pair]
  exact h.2

/-- Unstable and stable columns in that order. -/
structure Axes where
  b : ℝ
  u : Plane
  s : Plane
  independent : wedge u s ≠ 0

def Axes.Fits (a : Axes) (U : PairOp) : Prop :=
  1 < |a.b| ∧ a.b + a.b⁻¹ = Elliptic.tr (ofPairOp U) ∧ ‖a.u‖ = 1 ∧ ‖a.s‖ = 1 ∧
    ofPairOp U a.u = a.b • a.u ∧ ofPairOp U a.s = a.b⁻¹ • a.s

theorem exists_axes (U : PairOp) : ∃ a : Axes, Block U → a.Fits U := by
  by_cases h : Block U
  · obtain ⟨b,u,s,hb,ht,hu,hs,he,hf,hw⟩ := end_frame h.det h.hyper
    exact ⟨⟨b,u,s,hw⟩,fun _ => ⟨hb,ht,hu,hs,he,hf⟩⟩
  · refine ⟨⟨1,asPair.symm Hyperbolic.e₁,asPair.symm Hyperbolic.e₂,?_⟩,fun h' => (h h').elim⟩
    rw [← wedge_pair, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, Hyperbolic.wedge_basis]
    exact one_ne_zero

def axes (U : PairOp) : Axes := Classical.choose (exists_axes U)

theorem Block.fits (h : Block U) : (axes U).Fits U := Classical.choose_spec (exists_axes U) h

def markFrame (U : PairOp) : Pair ≃L[ℝ] Pair :=
  (frame _ _ (axes U).independent).trans asPair

theorem markFrame_apply (U : PairOp) (p : Pair) :
    asPair.symm (markFrame U p) = p.1 • (axes U).u + p.2 • (axes U).s := by
  rw [markFrame, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply,
    frame_apply]

theorem Block.diagonal (h : Block U) (p : Pair) :
    U (markFrame U p) = markFrame U ((axes U).b * p.1, (axes U).b⁻¹ * p.2) := by
  obtain ⟨_,_,_,_,hu,hs⟩ := h.fits
  have hdiag := frame_diagonal (axes U).independent hu hs p
  rw [← hdiag]
  unfold markFrame
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, ofPairOp_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The coordinate allowed by the homogeneous boundary condition. -/
def along (U : PairOp) : BandSide → Plane
  | .past => (axes U).u
  | .future => (axes U).s

/-- The other coordinate enters the scalar matching row. -/
def across (U : PairOp) : BandSide → Plane
  | .past => (axes U).s
  | .future => (axes U).u

theorem Block.endpoint (h : Block U) (d : BandSide) :
    ‖along U d‖ = 1 ∧ ‖across U d‖ = 1 ∧
    HalfStay.Endpoint (ofPairOp U) d (along U d) := by
  obtain ⟨hb,ht,hu,hs,he,hf⟩ := h.fits
  cases d with
  | past => exact ⟨hu,hs,h.hyper,_,hb,ht,he⟩
  | future => exact ⟨hs,hu,h.hyper,_,hb,ht,hf⟩

theorem wedge_along (U : PairOp) (d : BandSide) :
    |orient.areaForm (along U d) (across U d)| = |wedge (axes U).u (axes U).s| := by
  cases d with
  | past => rfl
  | future => rw [along, across, orient.areaForm_swap, abs_neg]; rfl


section End

variable {J : Type*} [Fintype J]

/-- A full period derivative is diagonal in this product of physical
frames if each slot is transformed by its own marked two-dimensional block. -/
theorem diagonal (T : J → PairOp) (hT : ∀ j, Block (T j)) {D : Operator J}
    (hD : ∀ x j, D x j = T j (x j)) (x : Space J) :
    D (Wiring.block (fun j => markFrame (T j)) x) =
      Wiring.block (fun j => markFrame (T j))
        (UniformInverse.Profile.diagonal (fun j => (axes (T j)).b)
          (fun j => (axes (T j)).b⁻¹) x) := by
  funext j
  rw [hD]
  exact (hT j).diagonal (x j)

/-- One rate and one angular separation for all the slots in a single
period table. A table with no slots can use arbitrary positive margins. -/
def Margin (T : J → PairOp) (μ η : ℝ) : Prop :=
  UniformInverse.Profile.Gap μ (fun j => (axes (T j)).b) (fun j => (axes (T j)).b⁻¹) ∧
  ∀ j d, η ≤ |orient.areaForm (along (T j) d) (across (T j) d)|

end End

section Family

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]

def frames (T : ∀ k, S k → PairOp) : Wiring.Frames S :=
  fun k j => markFrame (T k j)

omit [∀ k, Fintype (S k)] in
/-- Equality of the marked internal period implies literal equality of
the two chosen frames, without any matching of other slots. -/
theorem shared (I : ∀ k, S k) {N : ℕ} {L R : ∀ k, S k → PairOp}
    {kind : Wiring.Edge N → K} (h : ∀ e f : Wiring.Edge N, f.val = e.val+1 →
      R (kind e) (I (kind e)) = L (kind f) (I (kind f))) :
    Wiring.Shared I (frames L) (frames R) kind := by
  intro e f hef
  exact congrArg markFrame (h e f hef)

/-- Common hyperbolic margin on the finite collection of profiles.
The same constant can also serve as a lower bound on the angle sine. -/
theorem eventual_margin [Finite K] {T : ∀ k, S k → PairOp}
    (hT : ∀ k j, Block (T k j)) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, ∀ k, Margin (T k) μ μ := by
  have hall : ∀ᶠ μ : ℝ in 𝓝[>] 0, ∀ k j,
      Real.exp μ ≤ |(axes (T k j)).b| ∧
      μ ≤ |wedge (axes (T k j)).u (axes (T k j)).s| := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro j
    have hb := (hT k j).fits.1
    have hw := abs_pos.mpr (axes (T k j)).independent
    have h₁ : ∀ᶠ μ : ℝ in 𝓝 0, Real.exp μ < |(axes (T k j)).b| :=
      (Real.continuous_exp.tendsto 0).eventually_lt_const (by rw [Real.exp_zero]; exact hb)
    exact ((h₁.and (gt_mem_nhds hw)).filter_mono nhdsWithin_le_nhds).mono
      fun _ h => ⟨h.1.le,h.2.le⟩
  filter_upwards [hall] with μ hμ k
  constructor
  · intro j
    refine ⟨(hμ k j).1,?_⟩
    rw [abs_inv,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos μ) (hμ k j).1
  · intro j d
    rw [wedge_along]
    exact (hμ k j).2

theorem finite_margins [Finite K] {L R : ∀ k, S k → PairOp}
    (hl : ∀ k j, Block (L k j)) (hr : ∀ k j, Block (R k j)) :
    ∃ μ : ℝ, 0 < μ ∧ (∀ k, Margin (L k) μ μ) ∧ ∀ k, Margin (R k) μ μ := by
  have hp : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ := self_mem_nhdsWithin
  exact (hp.and ((eventual_margin hl).and (eventual_margin hr))).exists

end Family
end Kirchhoff.Cascade.MarkedFrames
