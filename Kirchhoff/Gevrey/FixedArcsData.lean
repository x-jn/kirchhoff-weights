module

public import Kirchhoff.Analysis.TrialApproximation

@[expose] public section

/-!
# Matched arcs with fixed baseline and energy

The gluing schedule uses its field `N` only as the cutoff in the two offset
sums. Setting that cutoff to zero removes both sums exactly. The oscillator
set, time, sections, integer frequencies, scale and all steps remain unchanged.

Adapted from Jianuo Xu, `Cascade/Schedule` and `Analysis/TrialApproximation`,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.ArcTable

open Gluing Set

variable {N : ℕ} {w : ℕ → ℕ} {a r U η l u β E : ℝ}
  {e : Label ↪ ℕ} {H : ℕ → ℝ} {A : ArcTable N w}

def fixedRadius (η : ℝ) (H : ℕ → ℝ) (j : ℕ) : ℝ := Real.exp (-η * H j)

theorem fixedRadius_pos (η : ℝ) (H : ℕ → ℝ) (j : ℕ) : 0 < fixedRadius η H j :=
  Real.exp_pos _

/-- Only the offset cutoff changes. The actual truncation is the type `Mode N`. -/
def fixedPlan (A : ArcTable N w) (e : Label ↪ ℕ) (r a : ℝ) : Schedule (Mode N) :=
  { A.plan e r a with N := 0 }

@[simp] theorem fixedPlan_B (A : ArcTable N w) (e : Label ↪ ℕ) (r a : ℝ) :
    (A.fixedPlan e r a).B = 0 := by
  simp [Schedule.B, Gluing.offset, fixedPlan]

@[simp] theorem fixedPlan_G (A : ArcTable N w) (e : Label ↪ ℕ) (r a : ℝ) :
    (A.fixedPlan e r a).G = 0 := by
  simp [Schedule.G, Gluing.offset, fixedPlan]

@[simp] theorem fixedPlan_steps (A : ArcTable N w) (e : Label ↪ ℕ) (r a : ℝ) :
    (A.fixedPlan e r a).steps = Trial.offset w (4*N) := rfl

theorem fixedPlan_last (A : ArcTable N w) (e : Label ↪ ℕ) (r a : ℝ) :
    let P := A.fixedPlan e r a
    (P.omitIndex P.steps).val.1 = N :=
  schedule_last (fun i => freq (e i.val)) A.x (fun j => r * a ^ j) A.τ A.C

/-- Each passive label has the same prescribed radius at every occurrence. -/
structure FixedFits (A : ArcTable N w) (e : Label ↪ ℕ) (r a η : ℝ)
    (H : ℕ → ℝ) (l u β E : ℝ) : Prop where
  box : A.x ∈ A.data.box
  radii : A.data.R = fixedRadius η H
  durations : ∀ s t, Step s t → A.τ s ∈ Icc l u
  initial : let P := A.fixedPlan e r a
            0 < margin β E 0 0 (P.omitIndex 0) (P.y 0)
  matched : ∀ k < (A.fixedPlan e r a).steps, (A.fixedPlan e r a).MatchedAt β E k

/-- Restore exactly the positive section velocity at the fixed energy. -/
def fixedInput (β E : ℝ) (x : Table N w Pair) (s : Node N w) : Modal.State (Mode N) :=
  restore β E 0 0 (markMode s) (x s)

def fixedArc (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ) (x : Table N w Pair)
    (s : Node N w) : ℝ → Modal.State (Mode N) :=
  Modal.flow β (rates ω σ s) (fixedInput β E x s)

def fixedTransfer (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) (k : ℕ)
    (i : Mode N) : Pair ≃L[ℝ] Pair :=
  outgoing (ContinuousLinearEquiv.refl ℝ Pair) (fun s : Node N w =>
    transferEquiv β (rates ω σ s) (fixedInput β E x s) i (time x s)) k

theorem fixedTransfer_step (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair)
    {s t : Node N w} (h : Step s t) (i : Mode N) :
    fixedTransfer β E ω σ time x (stamp s) i =
      transferEquiv β (rates ω σ s) (fixedInput β E x s) i (time x s) := by
  unfold fixedTransfer
  rw [h.outgoing_eq]

theorem fixedPlan_state (hx : A.x ∈ A.data.box) (β E : ℝ) (s : Node N w) :
    (A.fixedPlan e r a).state β E (stamp s) = fixedInput β E A.x s := by
  rw [Schedule.state, fixedPlan_B, fixedPlan_G]
  change restore β E 0 0 (markedAt N w (stamp s)) (descend A.x (stamp s)) = _
  rw [markedAt_stamp, Data.descend_eq hx]
  rfl

theorem fixedPlan_scaled (A : ArcTable N w) (e : Label ↪ ℕ) (r a : ℝ)
    {s t : Node N w} (h : Step s t) :
    (A.fixedPlan e r a).scaled (stamp s) =
      rates (fun i => freq (e i.val)) (fun j => r * a ^ j) s :=
  schedule_scaled (fun i => freq (e i.val)) A.x (fun j => r * a ^ j) A.τ A.C h

theorem fixedPlan_arc (hx : A.x ∈ A.data.box) (β E : ℝ)
    {s t : Node N w} (h : Step s t) :
    (A.fixedPlan e r a).arc β E (stamp s) =
      fixedArc β E (fun i => freq (e i.val)) (fun j => r * a ^ j) A.x s := by
  rw [Schedule.arc, fixedPlan_B, sub_zero, fixedPlan_scaled _ _ _ _ h, fixedPlan_state hx]
  rfl

/-- The matching required from a fixed point is local to the two section nodes.
The chronological flattening uses the exact same outgoing scale and chart. -/
theorem FixedFits.of_steps
    (hx : A.x ∈ A.data.box) (hR : A.data.R = fixedRadius η H)
    (hd : ∀ s t, Step s t → A.τ s ∈ Icc l u)
    (h₀ : let P := A.fixedPlan e r a
          0 < margin β E 0 0 (P.omitIndex 0) (P.y 0))
    (h : ∀ s t, Step s t →
      Matched β (rates (fun i => freq (e i.val)) (fun j => r * a^j) s)
        (fixedInput β E A.x s) (A.τ s) (markMode s) (markMode t) (A.x s) (A.x t) (A.C s)) :
    A.FixedFits e r a η H l u β E := by
  refine ⟨hx, hR, hd, h₀, ?_⟩
  intro k hk
  obtain ⟨s, t, hs, rfl⟩ := step_at (N := N) (w := w) hk
  rw [Schedule.MatchedAt, fixedPlan_B, sub_zero, fixedPlan_scaled _ _ _ _ hs, fixedPlan_state hx]
  change Matched β _ _ ((A.plan e r a).duration (stamp s))
    ((A.plan e r a).omitIndex (stamp s)) ((A.plan e r a).omitIndex (stamp s + 1))
    ((A.plan e r a).y (stamp s)) ((A.plan e r a).y (stamp s + 1)) ((A.plan e r a).corr (stamp s))
  rw [plan, schedule_duration _ _ _ _ _ hs, schedule_mark, ← hs.stamp_eq, schedule_mark,
    schedule_table _ _ _ _ _ hx, schedule_table _ _ _ _ _ hx, schedule_corr _ _ _ _ _ hs]
  exact h s t hs

/-- A clipped fixed point may be used here once the passive transfers have
been proved exact on each step. -/
theorem matched_of_fixedTransfer {ω : Mode N → ℝ} {σ : ℕ → ℝ}
    {time : Table N w Pair → Node N w → ℝ} {c : Table N w Pair → Table N w Pair}
    {x : Table N w Pair} {s t : Node N w} {D : Correction (Mode N)}
    (hm : Matches c (fixedTransfer β E ω σ time) x) (h : Step s t)
    (hD : ∀ i : Mode N, i ∈ D.active ↔ i.val ∈ activeAt (edge s))
    (hcross : (fixedArc β E ω σ x s (time x s)).1 (markMode t) = 0 ∧
      0 < (fixedArc β E ω σ x s (time x s)).2 (markMode t))
    (hlin : D.LinearStep (markMode s) (markMode t) (x s) (fixedArc β E ω σ x s (time x s)))
    (hc : D.Fixed (markMode s) (markMode t) (c x s) (c x t)) :
    Matched β (rates ω σ s) (fixedInput β E x s) (time x s)
      (markMode s) (markMode t) (x s) (x t) D := by
  have hD' : ∀ i ∈ D.active, i.val ∈ activeAt (edge t) := by
    rw [← h.1]
    exact fun i => (hD i).mp
  refine ⟨(hD _).mpr (omitted_active s), (hD _).mpr ?_, hcross.1, hcross.2, hlin, ?_, ?_⟩
  · rw [h.1]
    exact omitted_active t
  · unfold Correction.Fixed
    rw [hm.restrict_eq s (fun i => (hD i).mp), hm.restrict_eq t hD']
    exact hc
  · intro i hi
    have hp := hm.2 s t h i (fun hi' => hi ((hD i).mpr hi'))
    rw [fixedTransfer_step β E ω σ time x h i, transferEquiv_apply] at hp
    exact Or.inr hp.symm

/-- The empty truncation supplies the auxiliary index N = 0. -/
def emptyFixed (w : ℕ → ℕ) (η : ℝ) (H : ℕ → ℝ) : ArcTable 0 w where
  data := ⟨0, 0, 0, η, fixedRadius η H, 0, 0⟩
  x := 0
  τ := 0
  C s := Fin.elim0 s.1

theorem emptyFixed_fits (hE : 0 < E) : (emptyFixed w η H).FixedFits e r a η H l u β E := by
  refine ⟨⟨fun s => Fin.elim0 s.1, fun s => Fin.elim0 s.1,
    fun s => Fin.elim0 s.1, fun s => Fin.elim0 s.1⟩, rfl, fun s => Fin.elim0 s.1, ?_, ?_⟩
  · have h0 : (emptyFixed w η H).x = 0 := rfl
    simp [fixedPlan, plan, schedule, margin, Modal.Mark.margin, h0, descend, hE]
  · intro k hk
    simp at hk

namespace FixedFits

theorem initial_margin (h : A.FixedFits e r a η H l u β E) :
    let P := A.fixedPlan e r a
    0 < margin β E P.B P.G (P.omitIndex 0) (P.y 0) := by
  dsimp only
  rw [fixedPlan_B, fixedPlan_G]
  exact h.initial

theorem terminal (h : A.FixedFits e r a η H l u β E) (i : Mode N) (hi : i.val.1 < N) :
    let P := A.fixedPlan e r a
    ‖P.y P.steps i‖ ≤ fixedRadius η H i.val.1 := by
  rw [← h.radii]
  exact schedule_terminal_bound (fun i => freq (e i.val)) A.x (fun j => r * a ^ j)
    A.τ A.C h.box i hi

theorem passive_input (h : A.FixedFits e r a η H l u β E)
    (s : Node N w) (i : Mode N) (hi : i.val ∉ activeAt (edge s)) :
    let z := (A.fixedPlan e r a).state β E (stamp s)
    |z.1 i| ≤ fixedRadius η H i.val.1 ∧ |z.2 i| ≤ fixedRadius η H i.val.1 := by
  have hne : i ≠ markMode s := by
    rintro rfl
    exact hi (omitted_active s)
  have hb := A.data.passive h.box s i hi
  rw [h.radii] at hb
  have hc : |(A.x s i).1| ≤ fixedRadius η H i.val.1 ∧
      |(A.x s i).2| ≤ fixedRadius η H i.val.1 := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hb
  change |(slot ((A.fixedPlan e r a).state β E (stamp s)) i).1| ≤ _ ∧
    |(slot ((A.fixedPlan e r a).state β E (stamp s)) i).2| ≤ _
  rw [fixedPlan_state h.box, fixedInput, slot_restore _ _ _ _ _ hne]
  exact hc

theorem energy (h : A.FixedFits e r a η H l u β E) (t : ℝ) :
    Modal.energy β ((A.fixedPlan e r a).solution β E t) = E := by
  simpa only [fixedPlan_B, fixedPlan_G, sub_zero, add_zero, mul_zero, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div] using
      (A.fixedPlan e r a).energy_eq h.initial_margin t

theorem energy_step (h : A.FixedFits e r a η H l u β E) {s t : Node N w} (hst : Step s t) :
    Modal.energy β ((A.fixedPlan e r a).state β E (stamp s)) = E := by
  rw [← ((A.fixedPlan e r a).assemble h.initial_margin h.matched hst.stamp_lt.le).2]
  exact h.energy _

theorem physical_time (h : A.FixedFits e r a η H l u β E) (ha : 1 < a) (hr : 0 < r) :
    let P := A.fixedPlan e r a
    ∀ m, m < 4*N → ∀ k, k < Trial.length w m →
      P.duration (Trial.offset w m + k) / P.scale (Trial.offset w m + k) ∈
        Icc (l / (r*a^(m/4))) (u / (r*a^(m/4))) := by
  apply Clock.step_bound_of_trial (τ := (A.fixedPlan e r a).duration)
    (σ := (A.fixedPlan e r a).scale) ha hr
  · intro s t hst
    exact (schedule_duration (fun i => freq (e i.val)) A.x (fun j => r * a ^ j)
      A.τ A.C hst).symm ▸ h.durations s t hst
  · intro s t hst
    exact schedule_scale (fun i => freq (e i.val)) A.x (fun j => r * a ^ j) A.τ A.C hst

end FixedFits

#print axioms FixedFits.of_steps
#print axioms matched_of_fixedTransfer
#print axioms FixedFits.energy

end Kirchhoff.Cascade.Trial.ArcTable
