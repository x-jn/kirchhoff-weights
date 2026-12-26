module

public import Kirchhoff.Cascade.TrialBracket
public import Kirchhoff.Cascade.CutFrame
public import Kirchhoff.Cascade.Wiring

@[expose] public section

/-!
# Selecting the physical return branch at every trial step

A signed step index is read in the common source coordinates of its cut.
Positive indices use the target section, with the cut frame undone. The
resulting branch has the same time at every input, including the unjoined
reference, and is safe on the segment from that reference to every trial.
-/

noncomputable section

namespace Kirchhoff.Cascade.TrialArc.FromCuts

open Set Trial ReturnResidual Modal Modal.Mark Factors
open MarkTemplates (inclusion active)

variable {N : ℕ} {w : ℕ → ℕ} {s t : Node N w} {d : Data N w Pair}
  {ι : Type} [Fintype ι] [DecidableEq ι] {o k : ι} {D m v r β E : ℝ}
  {τ : Table N w Pair → ℝ}

/-- Interpolation can be performed before taking section coordinates. -/
def segments (d : Data N w Pair) : Set (Table N w Pair) :=
  {z | ∃ y ∈ d.box, z ∈ segment ℝ d.ref y}

theorem subset_segments (d : Data N w Pair) : d.box ⊆ segments d :=
  fun y hy => ⟨y, hy, right_mem_segment ..⟩

def readAt (s : Node N w) (i : Axis o) (hc : Fintype.card (Axis o) = slotCount (edge s))
    (y : Table N w Pair) : Coords o :=
  ActiveSlots.extract (profileSlot s i hc) (y s)

theorem readAt_segment (s : Node N w) (i : Axis o)
    (hc : Fintype.card (Axis o) = slotCount (edge s))
    {x : Table N w Pair} (hx : x ∈ d.box) {q : Coords o}
    (hq : q ∈ segment ℝ (readAt s i hc d.ref) (readAt s i hc x)) :
    ∃ y ∈ segments d, readAt s i hc y = q := by
  obtain ⟨u,z,hu,hz,huz,rfl⟩ := hq
  exact ⟨_, ⟨x,hx,u,z,hu,hz,huz,rfl⟩, rfl⟩

/-- A local return realizes the assigned clock in one node's physical
coordinates. Safety is needed only on interpolations of trial inputs. -/
structure Checked (c : Branch o k) (A : Cut.Base ι)
    (read : Table N w Pair → Coords o) (d : Data N w Pair)
    (D m v r : ℝ) (τ : Table N w Pair → ℝ) : Prop where
  speed : v ≤ c.speed
  safe : ∀ y ∈ segments d, Safe c (A,read y) D m r
  clock : ∀ y, c.time (A,read y) = τ y

/-- A concrete branch and numbering at a trial node. -/
def Fits (s : Node N w) (o k : ι) (i : Axis o) (A : Cut.Base ι) (d : Data N w Pair)
    (D m v r : ℝ) (τ : Table N w Pair → ℝ) : Prop :=
  ∃ (c : Branch o k) (hc : Fintype.card (Axis o) = slotCount (edge s)),
    Checked c A (readAt s i hc) d D m v r τ

theorem Fits.change {o' k' : ι} {i : Axis o} {i' : Axis o'} {A A' : Cut.Base ι}
    (h : Fits s o k i A d D m v r τ)
    (ho : o = o') (hk : k = k') (hi : i.val = i'.val) (hA : A = A') :
    Fits s o' k' i' A' d D m v r τ := by
  subst o' k' A'
  have hi' : i = i' := Subtype.ext hi
  subst i'
  exact h

/-- The active chart used for a signed return number. -/
def side (s : Node N w) : Bool := decide (0 < (Wiring.time s).val)

theorem side_iff (s : Node N w) : side s = true ↔ chart s = edge s + 1 := by
  rw [Wiring.chart_time, side, decide_eq_true_eq]
  split <;> omega

theorem side_chart (s : Node N w) :
    chart s = edge s + (side s).toNat := by
  rw [Wiring.chart_time, side]
  by_cases h : 0 < (Wiring.time s).val
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

/-- An event described in the ambient coordinates of a four-edge pattern. -/
def AtEdge (s t : Node N w) (e : EdgeData) (β E : ℝ) (d : Data N w Pair)
    (D m v r : ℝ) (τ : Table N w Pair → ℝ) : Prop :=
  Fits s (inclusion (side s) e.1 0) (inclusion (side t) e.1 0)
    (CutFrame.inside (side s) e.1) (Cut.params β E (active e)) d D m v r τ

theorem low_indices (s : Node N w) (h : edge s % 4 = 0) :
    inclusion (side s) 0 0 = switchOmission s ∧
      (CutFrame.inside (side s) 0).val = (switchInternal s).val := by
  simp only [switchOmission, switchInternal, side_chart]
  cases side s <;> simp [h] <;> exact ⟨rfl, rfl⟩

theorem high_indices (s : Node N w) (h : edge s % 4 = 2) :
    inclusion (side s) 2 0 = switchOmission s ∧
      (CutFrame.inside (side s) 2).val = (switchInternal s).val := by
  simp only [switchOmission, switchInternal, side_chart]
  cases side s <;> simp [h] <;> exact ⟨rfl, rfl⟩

theorem AtEdge.switch {e : EdgeData} (h : AtEdge s t e β E d D m v r τ)
    (he : e.1.val = edge s % 4) (hst : Step s t) (hs : edge s % 2 = 0) :
    Fits s (switchOmission s) (switchOmission t) (switchInternal s)
      ((β,E), triple e) d D m v r τ := by
  obtain ⟨j,x,y⟩ := e
  change j.val = edge s % 4 at he
  have hj : j = 0 ∨ j = 2 := by omega
  rcases hj with rfl | rfl
  · have hu := low_indices s (by omega)
    have hw := low_indices t (by rw [← hst.1]; omega)
    exact Fits.change h hu.1 hw.1 hu.2 rfl
  · have hu := high_indices s (by omega)
    have hw := high_indices t (by rw [← hst.1]; omega)
    exact Fits.change h hu.1 hw.1 hu.2 rfl
theorem AtEdge.planar {e : EdgeData} (h : AtEdge s t e β E d D m v r τ)
    (he : e.1.val = edge s % 4) (hs : edge s % 2 ≠ 0) :
    Fits s (0 : Fin 2) 0 planarInternal ((β,E), endpoint false e) d D m v r τ := by
  obtain ⟨j,x,y⟩ := e
  change j.val = edge s % 4 at he
  have hj : j = 1 ∨ j = 3 := by omega
  rcases hj with rfl | rfl
  all_goals
    exact Fits.change h (by cases side s <;> rfl) (by cases side t <;> rfl)
      (by cases side s <;> rfl) rfl

variable {p : ℕ} [NeZero p] {a f g : ℝ} {b : Values p}

/-- One choice of each branch suffices for the velocity margin, all
interpolated inputs, and the clock both on and off the trial box. -/
theorem assemble
    {clock : Table N w Pair → Node N w → ℝ}
    (hmargin : ∀ s, 2*m^2 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => d.ref s i.val))
    (he : ∀ s t, Step s t →
      AtEdge s t (edgeData a f g b (edge s)) β E d D m v r (fun y => clock y s)) :
    ∃ B : Branches N w, B.Valid β E a f g D m v r b d ∧
      B.ValidSegment β E a f g D m r b d ∧
      ∀ s t, Step s t → ∀ y, B.time β E a f g b y s = clock y s := by
  have h₁ : ∀ s t, Step s t → ∀ hs : edge s % 2 = 0,
      ∃ c : Branch (switchOmission s) (switchOmission t),
        Checked c (switchParams β E a f g b s) (fun y => switchCoords y s hs)
          d D m v r (fun y => clock y s) := by
    intro s t h hs
    obtain ⟨c, _, hc⟩ := (he s t h).switch rfl h hs
    exact ⟨c,hc⟩
  have h₂ : ∀ s t, Step s t → ∀ hs : edge s % 2 ≠ 0,
      ∃ c : Branch (0 : Fin 2) 0,
        Checked c (planarParams β E a f g b s) (fun y => planarCoords y s hs)
          d D m v r (fun y => clock y s) := by
    intro s t h hs
    obtain ⟨c, _, hc⟩ := (he s t h).planar rfl hs
    exact ⟨c,hc⟩
  choose sw hsw using h₁
  choose pl hpl using h₂
  let B : Branches N w := ⟨sw, pl⟩
  refine ⟨B, ⟨hmargin, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro s t h hs
    exact ⟨(hsw s t h hs).speed, fun y hy =>
      (hsw s t h hs).safe y (subset_segments d hy)⟩
  · intro s t h hs
    exact ⟨(hpl s t h hs).speed, fun y hy =>
      (hpl s t h hs).safe y (subset_segments d hy)⟩
  · intro s t h hs x hx q hq
    obtain ⟨y,hy,rfl⟩ := readAt_segment s (switchInternal s) (Trial.switch_count s hs) hx hq
    exact (hsw s t h hs).safe y hy
  · intro s t h hs x hx q hq
    obtain ⟨y,hy,rfl⟩ := readAt_segment s planarInternal (planar_count s hs) hx hq
    exact (hpl s t h hs).safe y hy
  · intro s t h y
    by_cases hs : edge s % 2 = 0
    · exact (B.time_switch β E a f g b h hs y).trans ((hsw s t h hs).clock y)
    · exact (B.time_planar β E a f g b h hs y).trans ((hpl s t h hs).clock y)

end Kirchhoff.Cascade.TrialArc.FromCuts
