module

public import Kirchhoff.Cascade.EdgeSignedCut
public import Kirchhoff.Cascade.EdgeLabels
public import Kirchhoff.Cascade.MarkedTransfer

@[expose] public section

/-!
# Matching the ideal period matrices to the chronological trial

At a duplicated mark both incident edges use the same supported point
and the same whole period. An external mode in either chart has its own
frequency in this supported clock. These two identities tie the active
inverse to the transfers used in the passive waiting rule.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Modal Modal.Mark Factors MarkTemplates PassiveRoute

variable {p N : ℕ} [NeZero p] {w : ℕ → ℕ} {a f g β E : ℝ} {b : Values p}
    {B : Fin 4 → Return} {y : Key → Pair} {T : Key → ℝ}
    {tag : ℕ → Bool} {route : HalfStay.Route}

/-- The two endpoint tables, each in the common slot order. -/
abbrev periodTable (β E a f g : ℝ) (b : Values p) (y : Key → Pair)
    (B : Fin 4 → Return) (d : Bool) :=
  periods (branch a f g b B) (point β E a f g b y) (freq a f g b) (clock a) d

theorem chart_left (w : ℕ → ℕ) (e : Wiring.Edge N) :
    Trial.chart (Trial.Active.left w e) = Trial.edge (Trial.Active.left w e) + false.toNat := by
  simp [Trial.chart, Trial.Active.left, Wiring.index_first]

theorem chart_right (w : ℕ → ℕ) (e : Wiring.Edge N) :
    Trial.chart (Trial.Active.right w e) = Trial.edge (Trial.Active.right w e) + true.toNat := by
  simp only [Trial.chart, Trial.Active.right, Wiring.index_last, Wiring.edge_node, Bool.toNat_true]
  rw [ite_eq_right]
  unfold Trial.length
  omega

theorem key_at_node (ha : 0 < a) (f g : ℝ) (b : Values p) (tag : ℕ → Bool)
    (s : Trial.Node N w) (d : Bool) (hs : Trial.chart s = Trial.edge s + d.toNat) :
    endKey a f g b (kind p tag s.1) d = atMark a f g b (Trial.chart s) := by
  rw [hs]
  exact key_index ha f g b tag _ _


/-- The reference transfers even on an empty band use the actual
marked pair. This equality concerns a single complete period. -/
theorem physical_period_at (ha : 0 < a) (tag : ℕ → Bool)
    (hU : route.U = physicalPeriods a f g b (coeffAt β a f g b y)
      (physicalDuration a f g b T))
    (hy : ∀ m, y (atMark a f g b m) ∈ sectionSet β E 0)
    (ht : ∀ m, 0 ≤ T (atMark a f g b m))
    (hT : ∀ k d, (branch a f g b B k d).time (point β E a f g b y k d) =
      T (endKey a f g b k d))
    (s : Trial.Node N w) (d : Bool) (hs : Trial.chart s = Trial.edge s + d.toNat)
    (j : S (kind p tag s.1)) (hj : j ≠ I (kind p tag s.1)) :
    route.U (Trial.Active.modeAt I (kind_card p tag) s j).val (Trial.chart s) =
      Directions.ofPairOp (periodTable β E a f g b y B d (kind p tag s.1) j) := by
  let k := kind p tag s.1
  let q := point β E a f g b y k d
  have hk : endKey a f g b k d = atMark a f g b (Trial.chart s) :=
    key_at_node ha f g b tag s d hs
  have hx : start q =
      reflectPairs (fun _ => 1) (y (atMark a f g b (Trial.chart s))) := by
    change lift β E 0 (read 0 (y (endKey a f g b k d))) = _
    rw [hk, lift_read (hy _)]
    ext <;> simp [reflectPairs]
  have hτ := hT k d
  rw [hk] at hτ
  have hne : axes k d j ≠ inside k d := (axes_internal k d) ▸ (axes k d).injective.ne hj
  rw [hU]
  exact physical_mark_block (branch a f g b B k d) (pair k d) q (freq a f g b k)
    (clock a k d) free (axes k d j) hne ha _ _ (v := fun _ => 1) (by simp)
    (ht _) rfl (congrArg Prod.snd hk) hx hτ (mode_frequency ha f g b tag s d hs j)


/-- Every finite truncation has the same geometry. The tag schedule
need not be periodic. The internal matrices only depend on the two
supported modes and are identical at each copy of a mark. -/
theorem geometry (ha : 0 < a) (tag : ℕ → Bool)
    (hU : route.U = physicalPeriods a f g b (coeffAt β a f g b y)
      (physicalDuration a f g b T))
    (hy : ∀ m, y (atMark a f g b m) ∈ sectionSet β E 0)
    (ht : ∀ m, 0 ≤ T (atMark a f g b m))
    (hb : ∀ k d, point β E a f g b y k d ∈ (branch a f g b B k d).source)
    (hT : ∀ k d, (branch a f g b B k d).time (point β E a f g b y k d) =
      T (endKey a f g b k d)) :
    Trial.Active.Geometry (kind := kind (N := N) p tag) I (kind_card p tag)
      (periodTable β E a f g b y B false) (periodTable β E a f g b y B true) route w := by
  refine ⟨?_,?_,?_⟩
  · apply periods_shared hb (point_join b ha tag)
    intro m
    rw [hT, hT, endKey, endKey, key_adjacent ha]
  · intro e
    exact physical_period_at ha tag hU hy ht hT _ false (chart_left w e)
  · intro e
    exact physical_period_at ha tag hU hy ht hT _ true (chart_right w e)

end Kirchhoff.Cascade.EdgeTypes
