module

public import Kirchhoff.Cascade.TrialUpdate
public import Kirchhoff.Cascade.TrialFreeze
public import Kirchhoff.Analysis.Clock
public import Kirchhoff.Cascade.Trial
public import Kirchhoff.Cascade.Gluing

@[expose] public section

set_option linter.concreteInstances false

/-!
# From edge-local tables to a physical schedule

An edge includes both of its endpoint nodes. Consecutive edges store two
copies of one middle. A node time therefore determines its stored table only
after imposing agreement at joins. An outgoing step is unique even there.
The construction includes the empty truncation, whose first and last marks
coincide, and keeps the terminal offsets fixed for the entire trajectory.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Gluing Letter Set

variable {N : ℕ} {w : ℕ → ℕ}

/-- Omitted mode at an edge-local section. -/
def markMode (s : Node N w) : Mode N :=
  mode (omitted s) (active_retained (omitted_active s) (edge_lt s))

@[simp] theorem markMode_val (s : Node N w) : (markMode s).val = omitted s := rfl

theorem Join.markMode_eq {s t : Node N w} (h : Join s t) : markMode s = markMode t := by
  apply Subtype.ext
  simp [omitted, h.chart_eq]

open scoped Classical in
/-- Extension to chronological indices, using the last omitted mode for
indices without a local copy. This gives the correct mark also for `N = 0`. -/
def markedAt (N : ℕ) (w : ℕ → ℕ) (k : ℕ) : Mode N :=
  if h : ∃ s : Node N w, stamp s = k then markMode h.choose else mode (N, F) le_rfl

theorem markedAt_stamp (s : Node N w) : markedAt N w (stamp s) = markMode s := by
  have h : ∃ t : Node N w, stamp t = stamp s := ⟨s, rfl⟩
  rw [markedAt, dite_eq_left h]
  rcases stamp_cases h.choose_spec with he | hl | hr
  · rw [he]
  · exact hl.markMode_eq
  · exact hr.markMode_eq.symm

theorem last_chart {s : Node N w} (h : stamp s = offset w (4*N)) :
    index s = length w (edge s) ∧ chart s = 4*N := by
  have hle := (stamp_range s).2
  rw [h] at hle
  have he : edge s + 1 = 4*N :=
    le_antisymm (edge_lt s) ((offset_strictMono w).le_iff_le.mp hle)
  have hi : index s = length w (edge s) := by
    rw [stamp, ← he, offset_succ] at h
    exact Nat.add_left_cancel h
  exact ⟨hi, (chart_end hi).trans he⟩

theorem markedAt_last (N : ℕ) (w : ℕ → ℕ) :
    markedAt N w (offset w (4*N)) = mode (N, F) le_rfl := by
  unfold markedAt
  split
  · rename_i h
    apply Subtype.ext
    change omitted h.choose = (N, F)
    rw [omitted, (last_chart h.choose_spec).2]
    exact Prod.ext (by dsimp; omega) rfl
  · rfl

open scoped Classical in
/-- Choose the source of the outgoing step. A terminal node has no
outgoing step, so the value there is irrelevant. -/
def outgoing {α : Type*} (defaultValue : α) (f : Node N w → α) (k : ℕ) : α :=
  if h : k < offset w (4*N) then f (step_at h).choose else defaultValue

theorem Step.stamp_lt {s t : Node N w} (h : Step s t) : stamp s < offset w (4*N) := by
  have ht := stamp_le t
  rw [h.stamp_eq] at ht
  exact ht

theorem Step.outgoing_eq {α : Type*} {s t : Node N w} (h : Step s t)
    (defaultValue : α) (f : Node N w → α) : outgoing defaultValue f (stamp s) = f s := by
  rw [outgoing, dite_eq_left h.stamp_lt]
  obtain ⟨u, hu, he⟩ := (step_at h.stamp_lt).choose_spec
  exact congrArg f (step_unique hu h he).1

variable (ω : Mode N → ℝ) (x : Table N w Pair) (σ : ℕ → ℝ)
    (τ : Node N w → ℝ) (C : Node N w → Correction (Mode N))

/-- The scale is taken from the generation of the outgoing step.
The marked mode and stored coordinates agree on both copies of each join. -/
def schedule : Schedule (Mode N) where
  gen i := i.val.1
  N := N
  ω := ω
  steps := offset w (4*N)
  omitIndex := markedAt N w
  y := descend x
  scale := outgoing 1 (fun s : Node N w => σ (gen s))
  duration := outgoing 0 τ
  corr := outgoing (⟨∅, 0, 0, 0, 0⟩ : Correction (Mode N)) C

@[simp] theorem schedule_steps : (schedule ω x σ τ C).steps = offset w (4*N) := rfl

theorem schedule_last :
    (schedule ω x σ τ C).gen ((schedule ω x σ τ C).omitIndex (schedule ω x σ τ C).steps) = N := by
  change (markedAt N w (offset w (4*N))).val.1 = N
  rw [markedAt_last]
  rfl

theorem schedule_mark (s : Node N w) : (schedule ω x σ τ C).omitIndex (stamp s) = markMode s :=
  markedAt_stamp s

theorem schedule_table {D : Data N w Pair} (hx : x ∈ D.box) (s : Node N w) :
    (schedule ω x σ τ C).y (stamp s) = x s := Data.descend_eq hx s

theorem schedule_scale {s t : Node N w} (h : Step s t) :
    (schedule ω x σ τ C).scale (stamp s) = σ (gen s) :=
  h.outgoing_eq 1 (fun r => σ (gen r))

theorem schedule_duration {s t : Node N w} (h : Step s t) :
    (schedule ω x σ τ C).duration (stamp s) = τ s :=
  h.outgoing_eq 0 τ

theorem schedule_corr {s t : Node N w} (h : Step s t) :
    (schedule ω x σ τ C).corr (stamp s) = C s :=
  h.outgoing_eq (⟨∅, 0, 0, 0, 0⟩ : Correction (Mode N)) C

theorem schedule_scaled {s t : Node N w} (h : Step s t) :
    (schedule ω x σ τ C).scaled (stamp s) = fun i => ω i / σ (gen s) := by
  funext i
  rw [Schedule.scaled, schedule_scale ω x σ τ C h]
  rfl

theorem schedule_state {D : Data N w Pair} (hx : x ∈ D.box) (β E : ℝ) (s : Node N w) :
    (schedule ω x σ τ C).state β E (stamp s) =
    restore β E (schedule ω x σ τ C).B (schedule ω x σ τ C).G (markMode s) (x s) := by
  rw [Schedule.state, schedule_mark, schedule_table ω x σ τ C hx]

/-- Both sides of a join use the exact same restored physical state. -/
theorem schedule_join {s t : Node N w} (h : Join s t)
    {D : Data N w Pair} (hx : x ∈ D.box) (β E : ℝ) :
    restore β E (schedule ω x σ τ C).B (schedule ω x σ τ C).G (markMode s) (x s) =
    restore β E (schedule ω x σ τ C).B (schedule ω x σ τ C).G (markMode t) (x t) := by
  rw [h.markMode_eq, hx.2.2.2 s t h]

/-- A bound at each earlier terminal label follows from the trial box,
independently of the choice of local representative at a middle. -/
theorem schedule_terminal_bound {D : Data N w Pair} (hx : x ∈ D.box) (i : Mode N)
    (hi : i.val.1 < N) :
    ‖(schedule ω x σ τ C).y (schedule ω x σ τ C).steps i‖ ≤ D.R i.val.1 := by
  have hN : 0 < N := Nat.zero_lt_of_lt hi
  let s : Node N w := node (show 4*N - 1 < 4*N by omega) (le_refl (length w (4*N-1)))
  have hs : stamp s = offset w (4*N) := by
    change offset w (4*N-1) + length w (4*N-1) = offset w (4*N)
    rw [← offset_succ, Nat.sub_add_cancel (by omega : 1 ≤ 4*N)]
  have hm := last_chart hs
  rw [schedule_steps, ← hs, schedule_table ω x σ τ C hx]
  apply hx.2.1 s (.inr hm.1) i
  rw [hm.2, support_start]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h) <;> rw [h] at hi <;> exact lt_irrefl _ hi

/-! ## The physical clock of the schedule -/

/-- Generation lengths are computed from the same durations used by the
assembled trajectory. They are extended by zero at and beyond the cutoff. -/
def genDuration (w : ℕ → ℕ) (P : Schedule (Mode N)) : ℕ → ℝ :=
  Clock.duration w (fun _ k => P.duration k / P.scale k) N

theorem genDuration_zero (w : ℕ → ℕ) (P : Schedule (Mode N)) {j : ℕ} (hj : N ≤ j) :
    genDuration w P j = 0 := Clock.duration_zero hj

theorem genDuration_start (w : ℕ → ℕ) (P : Schedule (Mode N)) {j : ℕ} (hj : j ≤ N) :
    Duration.start (genDuration w P) j = P.time (offset w (4*j)) :=
  Clock.start_eq w (fun _ k => P.duration k / P.scale k) hj

theorem schedule_end :
    Duration.start (genDuration w (schedule ω x σ τ C)) N =
      (schedule ω x σ τ C).time (schedule ω x σ τ C).steps :=
  genDuration_start w _ le_rfl

/-- Each time of a generation, including its final point, lies on one of
the short arcs and has an explicit local time in the rescaled clock. -/
theorem schedule_cover {t : ℝ} {j : ℕ}
    (hσ : ∀ j, 0 < σ j) (hj : j < N)
    (ht : t ∈ Icc (Duration.start (genDuration w (schedule ω x σ τ C)) j)
      (Duration.start (genDuration w (schedule ω x σ τ C)) (j+1))) :
    ∃ s u : Node N w, Step s u ∧ gen s = j ∧
      ∃ r ∈ Icc 0 (τ s), t = (schedule ω x σ τ C).time (stamp s) +
        r / (schedule ω x σ τ C).scale (stamp s) := by
  let P := schedule ω x σ τ C
  obtain ⟨s, u, h, hg, hl⟩ := Clock.step_cover (w := w)
    (dt := fun _ k => P.duration k / P.scale k) hj ht
  change t ∈ Icc (P.time (stamp s)) (P.time (stamp u)) at hl
  rw [h.stamp_eq, Schedule.time_succ] at hl
  have hs : 0 < P.scale (stamp s) := by
    rw [show P.scale (stamp s) = _ from schedule_scale ω x σ τ C h]
    exact hσ _
  refine ⟨s, u, h, hg, (t - P.time (stamp s)) * P.scale (stamp s),
    ⟨mul_nonneg (sub_nonneg.mpr hl.1) hs.le, ?_⟩, ?_⟩
  · rw [← schedule_duration ω x σ τ C h]
    exact (le_div_iff₀ hs).mp (sub_le_iff_le_add'.mpr hl.2)
  · change t = P.time (stamp s) +
      (t - P.time (stamp s)) * P.scale (stamp s) / P.scale (stamp s)
    rw [mul_div_cancel_right₀ _ hs.ne', add_sub_cancel]

/-- Bounds for the full generation, independent of the truncation. -/
theorem schedule_bounds [Kirchhoff.Cascade.Growth] {J W j : ℕ} {a R l u : ℝ}
    (hJ : 1 ≤ J) (ha : 1 < a) (hR : 0 < R) (hl : 0 < l) (hlu : l ≤ u)
    (hw : ∀ m, w m ∈ Icc (Waiting.base J m) (Waiting.base J m + W))
    (hτ : ∀ s t, Step s t → τ s ∈ Icc l u) (hσ : ∀ j, σ j = R * a ^ j) (hj : j < N) :
    genDuration w (schedule ω x σ τ C) j ∈
      Icc (Clock.lower J a R l j) (Clock.upper J W a R u j) := by
  apply Clock.bounds hJ ha hR hl hlu hw _ hj
  apply Clock.step_bound_of_trial (τ := (schedule ω x σ τ C).duration)
    (σ := (schedule ω x σ τ C).scale) ha hR
  · intro s t h
    rw [schedule_duration ω x σ τ C h]
    exact hτ s t h
  · intro s t h
    rw [schedule_scale ω x σ τ C h, hσ]

/-! ## Consistency with the offsets used before matching -/

/-- The zero-extension convention for trial tables gives the same two sums
as the finite trajectory, excluding both labels of generation `N`. -/
theorem schedule_offset (P : Pair →L[ℝ] ℝ) :
    Gluing.offset (schedule ω x σ τ C).gen N
      (fun i => P ((schedule ω x σ τ C).y (schedule ω x σ τ C).steps i)) =
    Data.terminal P x := by
  unfold Gluing.offset Data.terminal Freeze.terminal
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun (i : Mode N) _ => i.val)
  · intro i hi
    exact mem_terminalLabels.mpr (Finset.mem_filter.mp hi).2
  · intro i _ j _ h
    exact Subtype.ext h
  · intro i hi
    have h := mem_terminalLabels.mp hi
    exact ⟨mode i h.le, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  · intro i _
    rw [Data.component, array, dite_eq_left (mem_allLabels.mp i.property), Nat.add_zero]
    rfl

theorem schedule_B :
    (schedule ω x σ τ C).B = Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
  schedule_offset ω x σ τ C (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem schedule_G :
    (schedule ω x σ τ C).G = Data.terminal (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
  schedule_offset ω x σ τ C (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem schedule_B_continuous : Continuous (fun x : Table N w Pair => (schedule ω x σ τ C).B) := by
  simp_rw [schedule_B]
  exact Data.terminal_continuous _

theorem schedule_G_continuous : Continuous (fun x : Table N w Pair => (schedule ω x σ τ C).G) := by
  simp_rw [schedule_G]
  exact Data.terminal_continuous _

/-! ## The trial matrices and the exact flow -/

/-- Relative frequencies are constant on every step of a generation. -/
def rates (ω : Mode N → ℝ) (σ : ℕ → ℝ) (s : Node N w) : Mode N → ℝ :=
  fun i => ω i / σ (gen s)

/-- Input to a single short arc, restored using both global offsets from
the trial table. -/
def inputState (β E : ℝ) (x : Table N w Pair) (s : Node N w) : Modal.State (Mode N) :=
  restore β E (Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x)
    (Data.terminal (ContinuousLinearMap.snd ℝ ℝ ℝ) x) (markMode s) (x s)

/-- All modes are evolved, including every passive coordinate. -/
def localArc (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ) (x : Table N w Pair)
    (s : Node N w) : ℝ → Modal.State (Mode N) :=
  Modal.flow (β - Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x)
    (rates ω σ s) (inputState β E x s)

theorem schedule_arc {D : Data N w Pair} (hx : x ∈ D.box) (β E : ℝ) {s t : Node N w}
    (h : Step s t) : (schedule ω x σ τ C).arc β E (stamp s) = localArc β E ω σ x s := by
  rw [Schedule.arc, schedule_scaled ω x σ τ C h, schedule_state ω x σ τ C hx, schedule_B,
    schedule_G]
  rfl

/-- At a chronological step use precisely the passive transfer of the
local arc from that step's input. The arbitrary fallback is never used
for an actual transfer. -/
def trialTransfer (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) (k : ℕ)
    (i : Mode N) : Pair ≃L[ℝ] Pair :=
  outgoing (ContinuousLinearEquiv.refl ℝ Pair) (fun s : Node N w =>
    transferEquiv (β - Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x)
      (rates ω σ s) (inputState β E x s) i (time x s)) k

theorem trialTransfer_step (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair)
    {s t : Node N w} (h : Step s t) (i : Mode N) :
    trialTransfer β E ω σ time x (stamp s) i =
      transferEquiv (β - Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x)
        (rates ω σ s) (inputState β E x s) i (time x s) := by
  unfold trialTransfer
  rw [h.outgoing_eq]

/-- The active coordinates of the fixed point agree with the corrected
table, with the source or target pair omitted as appropriate. -/
theorem Matches.restrict_eq {c : Table N w Pair → Table N w Pair}
    {T : Table N w Pair → ℕ → Mode N → Pair ≃L[ℝ] Pair} {x : Table N w Pair}
    (hm : Matches c T x) (s : Node N w) {A : Finset (Mode N)}
    (hA : ∀ i ∈ A, i.val ∈ activeAt (edge s)) :
    Gluing.restrict A (markMode s) (x s) = Gluing.restrict A (markMode s) (c x s) := by
  funext i
  unfold Gluing.restrict
  split
  · rename_i hi
    exact hm.1 s i (hA i hi.1)
  · rfl

/-- The actual trial transfer is computed on the coefficient of the same
trajectory used for all other coordinates, through the same stopping time. -/
theorem trialTransfer_eq (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair)
    (C : Node N w → Correction (Mode N)) {D : Data N w Pair} (hx : x ∈ D.box)
    (k : ℕ) (i : Mode N) :
    let P := schedule ω x σ (time x) C
    trialTransfer β E ω σ time x k i =
      transferEquiv (β - P.B) (P.scaled k) (P.state β E k) i (P.duration k) := by
  intro P
  by_cases hk : k < offset w (4*N)
  · obtain ⟨s, t, h, rfl⟩ := step_at (N := N) (w := w) hk
    dsimp only [P]
    rw [trialTransfer_step β E ω σ time x h, schedule_scaled ω x σ (time x) C h,
      schedule_duration ω x σ (time x) C h, schedule_state ω x σ (time x) C hx,
      schedule_B, schedule_G]
    rfl
  · have h0 : P.duration k = 0 := by
      change outgoing 0 (time x) k = 0
      exact dite_eq_right hk
    rw [h0, trialTransfer, outgoing, dite_eq_right hk]
    have h := transfer_solves (β - P.B) (P.scaled k) (P.state β E k) i 0
    obtain ⟨_, _, ha, hc, hb, hd⟩ := h
    ext p <;> simp [transferEquiv_apply, Frame.push, ha, hb, hc, hd]

/-- The fixed point matches every section except the omitted pair, which
is recovered from the energy and crossing sign in `Gluing.step`. The
linearized equation here uses the exact short-arc output. -/
theorem Matches.local_match {β E : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
    {time : Table N w Pair → Node N w → ℝ} {c : Table N w Pair → Table N w Pair}
    {x : Table N w Pair} {s t : Node N w} {A : Correction (Mode N)}
    (hm : Matches c (trialTransfer β E ω σ time) x) (h : Step s t)
    (hA : ∀ i : Mode N, i ∈ A.active ↔ i.val ∈ activeAt (edge s))
    (hcross : (localArc β E ω σ x s (time x s)).1 (markMode t) = 0 ∧
      0 < (localArc β E ω σ x s (time x s)).2 (markMode t))
    (hlin : A.LinearStep (markMode s) (markMode t) (x s) (localArc β E ω σ x s (time x s)))
    (hc : A.Fixed (markMode s) (markMode t) (c x s) (c x t)) :
    Matched (β - Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x) (rates ω σ s)
      (inputState β E x s) (time x s) (markMode s) (markMode t) (x s) (x t) A := by
  have hA' : ∀ i ∈ A.active, i.val ∈ activeAt (edge t) := by
    rw [← h.1]
    exact fun i => (hA i).mp
  refine ⟨(hA _).mpr (omitted_active s), (hA _).mpr ?_, hcross.1, hcross.2, hlin, ?_, ?_⟩
  · rw [h.1]
    exact omitted_active t
  · unfold Correction.Fixed
    rw [hm.restrict_eq s (fun i => (hA i).mp), hm.restrict_eq t hA']
    exact hc
  · intro i hi
    have hp := hm.2 s t h i (fun hi' => hi ((hA i).mpr hi'))
    rw [trialTransfer_step β E ω σ time x h i, transferEquiv_apply] at hp
    exact Or.inr hp.symm

/-- Reindex every local matching identity by physical step number. -/
theorem schedule_matched {β E : ℝ} {D : Data N w Pair} (hx : x ∈ D.box)
    (h : ∀ s t, Step s t →
      Matched (β - Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x)
        (rates ω σ s) (inputState β E x s) (τ s) (markMode s) (markMode t) (x s) (x t) (C s)) :
    ∀ k < (schedule ω x σ τ C).steps, (schedule ω x σ τ C).MatchedAt β E k := by
  intro k hk
  obtain ⟨s, t, hs, rfl⟩ := step_at (N := N) (w := w) hk
  rw [Schedule.MatchedAt, schedule_scaled ω x σ τ C hs, schedule_state ω x σ τ C hx,
    schedule_duration ω x σ τ C hs, schedule_mark, ← hs.stamp_eq, schedule_mark,
    schedule_table ω x σ τ C hx, schedule_table ω x σ τ C hx, schedule_corr ω x σ τ C hs,
    schedule_B, schedule_G]
  exact h s t hs
end Kirchhoff.Cascade.Trial
