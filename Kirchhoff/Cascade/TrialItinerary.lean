module

public import Kirchhoff.Cascade.TrialIdeal
public import Kirchhoff.Cascade.FarParameters

@[expose] public section

/-!
# From concrete return branches to the trial stopping rule

A mark or a section may be visited on either side of a central flight.
Every outgoing step has its own branch. The ideal and actual times below
are functions of a single trial table, with one choice at each step.
-/

noncomputable section

namespace Kirchhoff.Cascade.TrialArc

open Set Filter Trial ReturnResidual Modal Factors

/-- The section maps at all outgoing nodes of the finite problem. -/
structure Branches (N : ℕ) (w : ℕ → ℕ) where
  switch : ∀ s t : Node N w, Step s t → edge s % 2 = 0 →
    Mark.Branch (switchOmission s) (switchOmission t)
  planar : ∀ s t : Node N w, Step s t → edge s % 2 ≠ 0 →
    Mark.Branch (0 : Fin 2) 0

namespace Branches

variable {N p : ℕ} {w : ℕ → ℕ} [NeZero p]
  {β E a f g l D m v r R : ℝ} {b : Values p} {d : Data N w Pair}
  {B : Branches N w} {s t : Node N w}

/-- Common velocity, margin and time windows on the entire trial box. The
margin also applies to the final node, which has no outgoing branch. -/
structure Valid (B : Branches N w) (β E a f g D m v r : ℝ)
    (b : Values p) (d : Data N w Pair) : Prop where
  margin : ∀ s, 2*m^2 ≤ Mark.margin β E 0 0 (activeMark s) (fun i => d.ref s i.val)
  switch : ∀ s t, ∀ h : Step s t, ∀ hs : edge s % 2 = 0,
    v ≤ (B.switch s t h hs).speed ∧ ∀ x ∈ d.box,
      Safe (B.switch s t h hs) (switchParams β E a f g b s, switchCoords x s hs) D m r
  planar : ∀ s t, ∀ h : Step s t, ∀ hs : edge s % 2 ≠ 0,
    v ≤ (B.planar s t h hs).speed ∧ ∀ x ∈ d.box,
      Safe (B.planar s t h hs) (planarParams β E a f g b s, planarCoords x s hs) D m r

def stepTime (B : Branches N w) (β E a f g : ℝ) (b : Values p)
    (s t : Node N w) (h : Step s t) : Table N w Pair → ℝ :=
  if hs : edge s % 2 = 0 then
    fun x => (B.switch s t h hs).time (switchParams β E a f g b s, switchCoords x s hs)
  else
    fun x => (B.planar s t h hs).time (planarParams β E a f g b s, planarCoords x s hs)

open scoped Classical in
/-- No time is counted at a node without an outgoing step. -/
def time (B : Branches N w) (β E a f g : ℝ) (b : Values p)
    (x : Table N w Pair) (s : Node N w) : ℝ :=
  if h : ∃ t, Step s t then B.stepTime β E a f g b s h.choose h.choose_spec x else 0

theorem time_step (B : Branches N w) (β E a f g : ℝ) (b : Values p)
    (h : Step s t) (x : Table N w Pair) :
    B.time β E a f g b x s = B.stepTime β E a f g b s t h x := by
  have he : ∃ u, Step s u := ⟨t,h⟩
  rw [time, dite_eq_left he]
  have hu (u) (hg : Step s u) :
      B.stepTime β E a f g b s u hg = B.stepTime β E a f g b s t h := by
    have hut := (step_unique hg h rfl).2
    subst u
    rfl
  exact congrFun (hu _ he.choose_spec) x

theorem time_switch (B : Branches N w) (β E a f g : ℝ) (b : Values p)
    (h : Step s t) (hs : edge s % 2 = 0) (x : Table N w Pair) :
    B.time β E a f g b x s =
      (B.switch s t h hs).time (switchParams β E a f g b s, switchCoords x s hs) := by
  rw [time_step B β E a f g b h, stepTime, dite_eq_left hs]

theorem time_planar (B : Branches N w) (β E a f g : ℝ) (b : Values p)
    (h : Step s t) (hs : edge s % 2 ≠ 0) (x : Table N w Pair) :
    B.time β E a f g b x s =
      (B.planar s t h hs).time (planarParams β E a f g b s, planarCoords x s hs) := by
  rw [time_step B β E a f g b h, stepTime, dite_eq_right hs]

theorem continuous_switchCoords (s : Node N w) (hs : edge s % 2 = 0) :
    Continuous (fun x : Table N w Pair => switchCoords x s hs) :=
  (ActiveSlots.extract (profileSlot s (switchInternal s)
    (Trial.switch_count s hs))).continuous.comp (continuous_apply s)

theorem continuous_planarCoords (s : Node N w) (hs : edge s % 2 ≠ 0) :
    Continuous (fun x : Table N w Pair => planarCoords x s hs) :=
  (ActiveSlots.extract (profileSlot s planarInternal
    (planar_count s hs))).continuous.comp (continuous_apply s)

theorem Valid.continuous (h : B.Valid β E a f g D m v r b d) (hst : Step s t) :
    ContinuousOn (fun x => B.time β E a f g b x s) d.box := by
  rw [show (fun x => B.time β E a f g b x s) = B.stepTime β E a f g b s t hst
    from funext (B.time_step β E a f g b hst)]
  unfold stepTime
  split
  · rename_i hs
    exact (B.switch s t hst hs).contDiffOn_time.continuousOn.comp
      ((continuous_const.prodMk (continuous_switchCoords s hs)).continuousOn)
      (fun x hx => ((h.switch s t hst hs).2 x hx).source)
  · rename_i hs
    exact (B.planar s t hst hs).contDiffOn_time.continuousOn.comp
      ((continuous_const.prodMk (continuous_planarCoords s hs)).continuousOn)
      (fun x hx => ((h.planar s t hst hs).2 x hx).source)

theorem Valid.reference (h : B.Valid β E a f g D m v r b d)
    (hl : l ≤ r - R) (hR : R ≤ r) :
    Far.Reference β E a l D m v R (Ω a f g b) d (B.time β E a f g b) := by
  refine ⟨h.margin, fun _ _ hst => h.continuous hst, ?_⟩
  intro x hx s t hst
  by_cases hs : edge s % 2 = 0
  · rw [B.time_switch β E a f g b hst hs]
    obtain ⟨hv, hsafe⟩ := h.switch s t hst hs
    exact switch_window hx hst hs (hsafe x hx) hl hR hv
  · rw [B.time_planar β E a f g b hst hs]
    obtain ⟨hv, hsafe⟩ := h.planar s t hst hs
    exact planar_window hx hst hs (hsafe x hx) hl hR hv
variable {J : ℕ} {κ L U : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
  {actual : Table N w Pair → Node N w → ℝ}

theorem Valid.stopped_switch (h : B.Valid β E a f g D m v r b d)
    (hR : 0 ≤ R) (hR' : R ≤ r)
    (he : Far.ArcEstimates β E a κ L U D m J (Ω a f g b) ω σ d)
    (hf : Far.Flights β E a κ L U l D m v R J (Ω a f g b) ω σ d
      (B.time β E a f g b) actual)
    (hclose : ∀ j, tubeFactor β E (Far.activeMax a U) D m * δ κ J j ^ 2 ≤ v/2)
    (hsmall : ∀ j, tubeFactor β E (Far.activeMax a U) D m * δ κ J j ^ 2 < L/2 * (v/2) * R)
    {x : Table N w Pair} (hx : x ∈ d.box) (hst : Step s t) (hs : edge s % 2 = 0) :
    Stopped (B.switch s t hst hs) (switchParams β E a f g b s) (switchCoords x s hs)
      (switchEquiv s hs) ω σ x D (Far.activeMax a U) m (L/2) r (δ κ J (gen s) ^ 2)
      (actual x s) := by
  have hf' := hf x hx s t hst
  rw [B.time_switch β E a f g b hst hs] at hf'
  obtain ⟨hv, hsafe⟩ := h.switch s t hst hs
  exact switch_stopped hx hst hs (hsafe x hx) (he x hx s).estimates hf'
    hR hR' hv (hclose _) (hsmall _)

theorem Valid.stopped_planar (h : B.Valid β E a f g D m v r b d)
    (hR : 0 ≤ R) (hR' : R ≤ r)
    (he : Far.ArcEstimates β E a κ L U D m J (Ω a f g b) ω σ d)
    (hf : Far.Flights β E a κ L U l D m v R J (Ω a f g b) ω σ d
      (B.time β E a f g b) actual)
    (hclose : ∀ j, tubeFactor β E (Far.activeMax a U) D m * δ κ J j ^ 2 ≤ v/2)
    (hsmall : ∀ j, tubeFactor β E (Far.activeMax a U) D m * δ κ J j ^ 2 < L/2 * (v/2) * R)
    {x : Table N w Pair} (hx : x ∈ d.box) (hst : Step s t) (hs : edge s % 2 ≠ 0) :
    Stopped (B.planar s t hst hs) (planarParams β E a f g b s) (planarCoords x s hs)
      (planarEquiv s hs) ω σ x D (Far.activeMax a U) m (L/2) r (δ κ J (gen s) ^ 2)
      (actual x s) := by
  have hf' := hf x hx s t hst
  rw [B.time_planar β E a f g b hst hs] at hf'
  obtain ⟨hv, hsafe⟩ := h.planar s t hst hs
  exact planar_stopped hx hst hs (hsafe x hx) (he x hx s).estimates hf'
    hR hR' hv (hclose _) (hsmall _)

end Branches

end Kirchhoff.Cascade.TrialArc
