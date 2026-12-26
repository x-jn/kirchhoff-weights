module

public import Kirchhoff.Cascade.MarkedFrames
public import Kirchhoff.Cascade.NetworkInverse
public import Kirchhoff.Cascade.TrialActive
public import Kirchhoff.Cascade.TrialBandCost

@[expose] public section

/-!
# Exterior boundary rows in the common marked frames

On the initial side the passive band approaches the unstable direction.
On the final side it approaches the stable direction. The factor one half
in the normal accounts for the maximum norm on the ordered pair. A single
operator error tolerance controls both scalar coefficients of every row.
-/

noncomputable section

namespace Kirchhoff.Cascade.MarkedFrames

open Module Directions Trial Trial.Active
open scoped Classical

local instance : Fact (finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩

variable {η μ : ℝ}

theorem normal_frame {e : Plane} (he : ‖e‖ = 1) (x : Plane) :
    normal 1 e (asPair x) = 1 / 2 * orient.areaForm e x := by
  rw [normal_apply, ContinuousLinearEquiv.symm_apply_apply, perp_apply, (empty_band he).2.1,
    he, inv_one, one_mul]

theorem projection {p : Pair →L[ℝ] ℝ} {e f : Plane} (hη : 0 < η)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hang : η ≤ |orient.areaForm e f|)
    (hp : ‖p - normal 1 e‖ ≤ η/8) :
    η/4 ≤ |p (asPair f)| ∧ |p (asPair e)| ≤ |p (asPair f)| := by
  have hd (x : Plane) (hx : ‖x‖ = 1) :
      |p (asPair x) - 1/2 * orient.areaForm e x| ≤ η/8 := by
    rw [← normal_frame he, ← Real.norm_eq_abs]
    exact ((p - normal 1 e).le_opNorm _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) ((asPair_bound x).trans_eq hx)).trans hp)
  have hf' := hd f hf
  have he' := hd e he
  rw [Orientation.areaForm_apply_self, mul_zero, sub_zero] at he'
  have hdiff := abs_sub_abs_le_abs_sub (1/2 * orient.areaForm e f) (p (asPair f))
  rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hdiff
  constructor <;> linarith

@[simp] theorem markFrame_first (U : PairOp) : markFrame U (1,0) = asPair (axes U).u := by
  apply asPair.symm.injective
  rw [markFrame_apply, ContinuousLinearEquiv.symm_apply_apply]
  simp

@[simp] theorem markFrame_second (U : PairOp) : markFrame U (0,1) = asPair (axes U).s := by
  apply asPair.symm.injective
  rw [markFrame_apply, ContinuousLinearEquiv.symm_apply_apply]
  simp

section Family

variable {N b : ℕ} {w : ℕ → ℕ} {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {kind : Wiring.Edge N → K} {L R : ∀ k, S k → PairOp}
    {T : ℕ → Mode N → Transfer} {v : Node N w → Mode N → Plane}
    (I : ∀ k, S k) (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)

/-- The right row reads the unstable coefficient first, the left row
reads the stable coefficient first. Both bounds hold for every cutoff. -/
theorem projection_gap (hη : 0 < η)
    (hl : ∀ k j, Block (L k j)) (hr : ∀ k j, Block (R k j))
    (hlm : ∀ k, Margin (L k) μ η) (hrm : ∀ k, Margin (R k) μ η)
    (hvl : ∀ (e : Wiring.Edge N) (j : S (kind e)), j ≠ I (kind e) →
      v (left w e) (modeAt I hc (left w e) j) = along (L (kind e) j) .past)
    (hvr : ∀ (e : Wiring.Edge N) (j : S (kind e)), j ≠ I (kind e) →
      v (right w e) (modeAt I hc (right w e) j) = along (R (kind e) j) .future)
    (hp : ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      i.val ∉ supportAt (chart s) →
        ‖boundaryRow b T s i (v s i) - normal 1 (v s i)‖ ≤ η/8) :
    Wiring.ProjectionGap I (frames L) (frames R) (rows I hc b T v) (η/4) := by
  intro e j hj
  have hbound (s : Node N w) (hs : Endpoint s) (j : S (kind s.1))
      (hj : j ≠ I (kind s.1)) :
      ‖row I hc b T v s j - normal 1 (v s (modeAt I hc s j))‖ ≤ η/8 :=
    hp s hs _ (modeAt_active I hc s j) (profileSlot_external _ _ hj)
  have h₁ := hbound (left w e) (left_endpoint w e) j hj
  have h₂ := hbound (right w e) (right_endpoint w e) j hj
  rw [hvl e j hj] at h₁
  rw [hvr e j hj] at h₂
  obtain ⟨hlu,hls,_⟩ := (hl (kind e) j).endpoint .past
  obtain ⟨hrs,hru,_⟩ := (hr (kind e) j).endpoint .future
  have h₃ := projection hη hlu hls ((hlm _).2 j .past) h₁
  have h₄ := projection hη hrs hru ((hrm _).2 j .future) h₂
  simp only [frames, markFrame_first, markFrame_second]
  exact ⟨h₄.1,h₄.2,h₃⟩


/-- The untested entries of a table are assigned a fixed unit vector.
The entries at switches depend on the common physical period alone. -/
def selected (p : HalfStay.Route) (s : Node N w) (i : Mode N) : Plane :=
  let U := ofPairOp.symm (p.U i.val (chart s))
  if Block U then along U (switchSide s) else asPair.symm (1,0)

theorem selected_unit (p : HalfStay.Route) (s : Node N w) (i : Mode N) :
    ‖selected p s i‖ = 1 := by
  unfold selected
  dsimp only
  split
  · rename_i h
    exact (h.endpoint _).1
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num

theorem selected_of_block {U : PairOp} (h : Block U)
    {p : HalfStay.Route} {s : Node N w} {i : Mode N}
    (ht : p.U i.val (chart s) = ofPairOp U) :
    selected p s i = along U (switchSide s) := by
  simp only [selected, ht, ContinuousAlgEquiv.symm_apply_apply, ite_eq_left h]

theorem switch_left (w : ℕ → ℕ) (e : Wiring.Edge N) :
    switchSide (left w e) = .past := by
  rw [switchSide, ite_eq_left (Wiring.index_first e)]

theorem switch_right (w : ℕ → ℕ) (e : Wiring.Edge N) :
    switchSide (right w e) = .future := by
  have hn : index (right w e) ≠ 0 := by
    rw [right, Wiring.index_last]
    exact (length_pos ..).ne'
  rw [switchSide, ite_eq_right hn]

/-- The same choice of unit directions drives the passive estimates and
the active boundary rows, including when the past band is empty. -/
theorem selected_directions {p : HalfStay.Route}
    (hl : ∀ k j, Block (L k j)) (hr : ∀ k j, Block (R k j))
    (hpl : ∀ (e : Wiring.Edge N) (j : S (kind e)), j ≠ I (kind e) →
      p.U (modeAt I hc (left w e) j).val (chart (left w e)) = ofPairOp (L (kind e) j))
    (hpr : ∀ (e : Wiring.Edge N) (j : S (kind e)), j ≠ I (kind e) →
      p.U (modeAt I hc (right w e) j).val (chart (right w e)) = ofPairOp (R (kind e) j)) :
    SwitchDirections (w := w) (N := N) p (selected p) ∧
    (∀ (e : Wiring.Edge N) (j : S (kind e)), j ≠ I (kind e) →
      selected p (left w e) (modeAt I hc (left w e) j) = along (L (kind e) j) .past) ∧
    (∀ (e : Wiring.Edge N) (j : S (kind e)), j ≠ I (kind e) →
      selected p (right w e) (modeAt I hc (right w e) j) = along (R (kind e) j) .future) := by
  refine ⟨⟨selected_unit p, ?_⟩,?_,?_⟩
  · intro s hs
    have hex (s : Node N w) (i : Mode N) (ha : i.val ∈ activeAt (edge s))
        (he : i.val ∉ supportAt (chart s)) :
        ∃ j, j ≠ I (kind s.1) ∧ modeAt I hc s j = i := by
      have hne : i.val ≠ omitted s := fun h => he (by simp [support_chart,h])
      obtain ⟨j,rfl⟩ := modeAt_covers I hc ha hne
      exact ⟨j, fun h => he (by simp [support_chart,h]),rfl⟩
    rcases side_cases hs with hs' | hs'
    · rw [hs']
      intro i ha he
      obtain ⟨j,hj,rfl⟩ := hex _ i ha he
      rw [selected_of_block (hl _ _) (hpl s.1 j hj), hpl s.1 j hj]
      exact ((hl (kind s.1) j).endpoint _).2.2
    · rw [hs']
      intro i ha he
      obtain ⟨j,hj,rfl⟩ := hex _ i ha he
      rw [selected_of_block (hr _ _) (hpr s.1 j hj), hpr s.1 j hj]
      exact ((hr (kind s.1) j).endpoint _).2.2
  · intro e j hj
    rw [selected_of_block (hl _ _) (hpl e j hj), switch_left]
  · intro e j hj
    rw [selected_of_block (hr _ _) (hpr e j hj), switch_right]

end Family
end Kirchhoff.Cascade.MarkedFrames
