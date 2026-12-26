module

public import Kirchhoff.Slow.Flight

@[expose] public section

/-!
# Smoothness and quadratic estimates for the lifted return

Vary the second-order term independently, derive a smooth first hit,
and then impose its physical value. The fast time and state are constant
on the auxiliary zero slice even while the slow variables evolve.
-/

noncomputable section

open Set Real Filter Topology
open scoped ContDiff

namespace Kirchhoff.Slow.Flight

open Certificate.Event Certificate.Physical
open Coordinates (Pair)
open Rotation (State)
open Arc (Data)
open Section (Side lowPair highPair)
open PlanarArc (index other curve lowPair_curve highPair_curve curve_zero)

variable {a : Pair} {full : Bool}

/-- An extra independent parameter multiplies the quadratic error. -/
abbrev Aug := ℝ × Data

def params (u : Aug) : LocalFlow.Params := (u.1, u.2.1)

def entry (s : Side) (u : Aug) : State :=
  Section.state s u.2.2
    (Section.position β level u.2.2.1 + u.1 * Section.correction s β level u.2)

theorem entry_zero (s : Side) (hz : a ∈ domain) (η : Pair) (ε : ℝ) :
    entry s (0, ε, a, η) = curve (index s) a η 0 := by
  have hx : 0 < Section.position β level a := by
    rw [Section.position_fixed]
    exact hz
  rw [curve_zero hz, Section.embed_zero s (z := (a, η)) (by norm_num [β]) hx]
  simp [entry]

theorem entry_parabola (s : Side) {d : Data} (hd : Section.Valid s β level d) :
    entry s (parabola d) = Section.embed s β level d := by
  rw [Section.embed, hd.expansion]
  rfl

theorem entry_smooth (s : Side) (hz : a ∈ domain) (hq : 0 < Coordinates.sq a) (η : Pair) :
    ContDiffAt ℝ ω (entry s) (0, 0, a, η) := by
  have hx : 0 < Section.position β level a := by
    rw [Section.position_fixed]
    exact hz
  have hβ : 0 < β := by norm_num [β]
  have hp := Section.smooth_position hβ hx
  have hc := Section.smooth_correction s (z := (a, η)) hβ hx hq
  exact (Section.smooth_state s).contDiffAt.comp
    (f := fun u : Aug => (u.2, Section.position β level u.2.2.1 +
      u.1 * Section.correction s β level u.2)) _
    (contDiffAt_snd.prodMk ((hp.comp (f := fun u : Aug => u.2.2.1) (0, 0, a, η) contDiffAt_snd.snd.fst).add
      (contDiffAt_fst.mul (hc.comp (f := fun u : Aug => u.2) (0, 0, a, η) contDiffAt_snd))))

structure Family (s : Side) (δ : ℝ) (a η : Pair) (Z : Aug → ℝ → State) : Prop where
  smooth : ∀ᶠ u in 𝓝 ((0, 0, a, η) : Aug), ∀ t, ContDiffAt ℝ ∞ (Function.uncurry Z) (u, t)
  start : ∀ u, Z u 0 = entry s u
  solves : ∀ᶠ w in 𝓝 (((0, 0, a, η), time a) : Aug × ℝ),
    LocalFlow.Trajectory β (ν s) (μ s) δ (params w.1) (Z w.1) w.2

theorem exists_family (s : Side) (δ : ℝ) (hz : a ∈ domain) (hq : 0 < Coordinates.sq a)
    (η : Pair) : ∃ Z, Family s δ a η Z := by
  obtain ⟨Y, hy, h0, _, ht⟩ :=
    LocalFlow.exists_lifted (flight_zero_of_pos s δ hz hq η).solves
  let Z := fun u : Aug => Y (params u) (entry s u)
  have hn := entry_smooth s hz hq η
  have hm : ContDiff ℝ ∞ params := by unfold params; fun_prop
  refine ⟨Z, ?_, fun _ => h0 _ _, ?_⟩
  · filter_upwards [hn.eventually (by simp)] with u hu t
    have he : ContDiffAt ℝ ∞ (entry s) u := hu.of_le (by simp)
    exact hy.contDiffAt.comp
      (f := fun w : Aug × ℝ => ((params w.1, entry s w.1), w.2)) _
      (((hm.contDiffAt.prodMk he).comp (f := fun w : Aug × ℝ => w.1) (u, t)
        contDiffAt_fst).prodMk contDiffAt_snd)
  · have hp : Tendsto Prod.fst (𝓝 (((0, 0, a, η), time a) : Aug × ℝ)) (𝓝 (0, 0, a, η)) :=
      continuousAt_fst.tendsto
    have hs : Tendsto Prod.snd (𝓝 (((0, 0, a, η), time a) : Aug × ℝ)) (𝓝 (time a)) :=
      continuousAt_snd.tendsto
    have he := hn.continuousAt.tendsto.comp hp
    rw [entry_zero s hz] at he
    have h := ((hm.continuous.tendsto _).comp hp).prodMk_nhds (he.prodMk_nhds hs)
    exact h.eventually ht

def velocity (s : Side) (Z : Aug → ℝ → State) (w : Aug × ℝ) : ℝ :=
  (lowPair s (Z w.1 w.2)).2

def event (s : Side) (Z : Aug → ℝ → State) : Aug → ℝ :=
  firstTime (velocity s Z)

def endpoint (s : Side) (Z : Aug → ℝ → State) (u : Aug) : State :=
  Z u (event s Z u)

def signed (s : Side) (Z : Aug → ℝ → State) (i : Fin 91) (u : Aug) : Pair :=
  highSign i.val • highPair s (endpoint s Z u)

structure Planar (s : Side) (Z : Aug → ℝ → State) (d : Data) : Prop where
  mem : d.2.1 ∈ domain
  low : ∀ t ∈ uIcc 0 (time d.2.1), lowPair s (Z (0, d) t) = (x (d.2.1, t), p (d.2.1, t))
  high : ∀ t ∈ uIcc 0 (time d.2.1), highPair s (Z (0, d) t) = (y (d.2.1, t), v (d.2.1, t))

variable {s : Side} {δ : ℝ} {η : Pair} {Z : Aug → ℝ → State} {d : Data}

theorem Planar.event_eq (h : Planar s Z d) : event s Z (0, d) = time d.2.1 := by
  obtain ⟨ht, hp, _, hn⟩ := time_spec_of_pos (z := d.2.1) h.mem
  refine firstTime_eq ht ?_ ?_
  · simpa only [velocity, h.low _ right_mem_uIcc] using hp
  · intro t hg
    have hm : t ∈ uIcc 0 (time d.2.1) := by
      rw [uIcc_of_le ht.le]
      exact ⟨hg.1.le, hg.2.le⟩
    simpa only [velocity, h.low _ hm] using (hn t hg).ne

theorem Planar.signed_eq (h : Planar s Z d) (i : Fin 91) :
    signed s Z i (0, d) = returnMap i d.2.1 := by
  rw [signed, endpoint, h.event_eq, h.high _ right_mem_uIcc]
  rfl

theorem Family.planar_near (hf : Family s δ a η Z) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) : ∀ᶠ d in 𝓝 ((0, a, η) : Data), Planar s Z d := by
  have ha : Tendsto (fun d : Data => d.2.1) (𝓝 ((0, a, η) : Data)) (𝓝 a) :=
    continuousAt_snd.fst.tendsto
  have ht := (time_smooth_of_mem hz).1.continuousAt.tendsto.comp ha
  have hs : Tendsto (fun d : Data => ((0, d) : Aug)) (𝓝 (0, a, η)) (𝓝 (0, 0, a, η)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hw := hs.prodMk_nhds ht
  have hc : Continuous Coordinates.sq := by unfold Coordinates.sq; fun_prop
  have hm : ∀ᶠ z in 𝓝 a, 0 < Coordinates.sq z :=
    continuousAt_const.eventually_lt hc.continuousAt hq
  filter_upwards [ha.eventually (domain_open.mem_nhds hz), ha.eventually hm,
    hw.eventually hf.solves] with d hd hdq hw
  have hγ : LocalFlow.Trajectory β (ν s) (μ s) δ (0, 0)
      (curve (index s) d.2.1 d.2.2) (time d.2.1) := by
    simpa using LocalFlow.trajectory_iff.mpr (PlanarArc.solves_of_pos hd hdq (index s) d.2.2 δ (time d.2.1))
  have h₀ : Z (0, d) 0 = curve (index s) d.2.1 d.2.2 0 := by
    rw [hf.start]
    exact entry_zero s hd _ _
  have he := LocalFlow.fast_eq (ε := d.1) (z := Z (0, d)) hw hγ (congrArg LocalFlow.fast h₀)
  refine ⟨hd, ?_, ?_⟩
  · intro t h
    rw [← lowPair_curve s d.2.1 d.2.2 t]
    cases s
    · have hu := congrArg Prod.fst (he h)
      exact hu
    · have hu := congrArg Prod.snd (he h)
      exact hu
  · intro t h
    rw [← highPair_curve s d.2.1 d.2.2 t]
    cases s
    · have hu := congrArg Prod.snd (he h)
      exact hu
    · have hu := congrArg Prod.fst (he h)
      exact hu

theorem Family.velocity_smooth (hf : Family s δ a η Z) :
    ∀ᶠ u in 𝓝 ((0, 0, a, η) : Aug), ∀ t, ContDiffAt ℝ ∞ (velocity s Z) (u, t) := by
  filter_upwards [hf.smooth] with u hu t
  cases s
  · exact (hu t).fst.fst.snd
  · exact (hu t).snd.snd

theorem Planar.deriv (h : Planar s Z d) {t : ℝ} (ht : t ∈ uIcc 0 (time d.2.1))
    (hs : ContDiffAt ℝ ∞ (velocity s Z) ((0, d), t)) :
    HasDerivAt (fun r => velocity s Z ((0, d), r)) (-c (d.2.1, t) * x (d.2.1, t)) t := by
  have hu : UniqueDiffOn ℝ (uIcc 0 (time d.2.1)) := by
    have hp := (time_spec_of_pos (z := d.2.1) h.mem).1
    rw [uIcc_of_le hp.le]
    exact uniqueDiffOn_Icc hp
  have hp : HasDerivWithinAt (fun r => velocity s Z ((0, d), r))
      (-c (d.2.1, t) * x (d.2.1, t)) (uIcc 0 (time d.2.1)) t :=
    (dp d.2.1 t).hasDerivWithinAt.congr_of_mem (fun r hr => by simp only [velocity, h.low r hr]) ht
  have hv := slope_deriv hs
  exact hv.congr_deriv ((hv.hasDerivWithinAt.derivWithin (hu t ht)).symm.trans
    (hp.derivWithin (hu t ht)))

/-- Joint regularity and the unmodified equations on a whole moving arc. -/
structure Regular (s : Side) (δ : ℝ) (Z : Aug → ℝ → State) (u : Aug) : Prop where
  smooth : ∀ t, ContDiffAt ℝ ∞ (Function.uncurry Z) (u, t)
  eventSmooth : ContDiffAt ℝ ∞ (event s Z) u
  pos : 0 < event s Z u
  root : velocity s Z (u, event s Z u) = 0
  transverse : slope (velocity s Z) (u, event s Z u) ≠ 0
  solves : LocalFlow.Trajectory β (ν s) (μ s) δ (params u) (Z u) (event s Z u)

theorem Family.regular_near (hf : Family s δ a η Z) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) :
    ∀ᶠ u in 𝓝 ((0, 0, a, η) : Aug), Regular s δ Z u := by
  have hp := (hf.planar_near hz hq).self_of_nhds
  have h0 : ∀ᶠ u in 𝓝 ((0, 0, a, η) : Aug), velocity s Z (u, 0) = 0 :=
    Eventually.of_forall fun u => by simp [velocity, hf.start, entry]
  obtain ⟨ht, hroot, hx, hn⟩ := time_spec_of_pos (z := a) hz
  have hx0 : 0 < x (a, 0) := by rw [x_zero]; exact hz
  have hs := hf.velocity_smooth.self_of_nhds
  obtain ⟨hτ, he⟩ := smooth_firstTime_near hf.velocity_smooth h0
    (hp.deriv left_mem_uIcc (hs 0)) (mul_ne_zero (neg_ne_zero.mpr (c_pos _).ne') hx0.ne')
    ht (by simpa only [velocity, hp.low _ right_mem_uIcc] using hroot)
    (hp.deriv right_mem_uIcc (hs _)) (mul_ne_zero (neg_ne_zero.mpr (c_pos _).ne') hx.ne)
    (fun t h => by
      have hm : t ∈ uIcc 0 (time a) := by rw [uIcc_of_le ht.le]; exact ⟨h.1.le, h.2.le⟩
      simpa only [velocity, hp.low t hm] using (hn t h).ne)
  have hT : Tendsto (event s Z) (𝓝 ((0, 0, a, η) : Aug)) (𝓝 (time a)) := by
    rw [← hτ]
    exact he.self_of_nhds.1.continuousAt.tendsto
  filter_upwards [hf.smooth, he, (tendsto_id.prodMk_nhds hT).eventually hf.solves] with u hu hd ht
  exact ⟨hu, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, ht⟩

theorem Regular.endpoint_smooth {u : Aug} (h : Regular s δ Z u) :
    ContDiffAt ℝ ∞ (endpoint s Z) u :=
  (h.smooth (event s Z u)).comp (f := fun v => (v, event s Z v)) u
    (contDiffAt_id.prodMk h.eventSmooth)

theorem Regular.signed_smooth {u : Aug} (h : Regular s δ Z u) (i : Fin 91) :
    ContDiffAt ℝ ∞ (signed s Z i) u := by
  have hs : ContDiffAt ℝ ∞ (fun v => highPair s (endpoint s Z v)) u := by
    cases s
    · exact h.endpoint_smooth.snd
    · exact h.endpoint_smooth.fst.fst
  exact hs.const_smul (highSign i.val)

theorem section_valid_near (s : Side) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) :
    ∀ᶠ d in 𝓝 ((0, a, η) : Data), Section.Valid s β level d := by
  apply Section.valid_near s (by norm_num [β]) _ hq
  rw [Section.position_fixed]
  exact hz

theorem Family.flight_near (hf : Family s δ a η Z) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) :
    ∀ᶠ d in 𝓝 ((0, a, η) : Data), IsFlight s δ d (Z (parabola d)) (event s Z (parabola d)) := by
  filter_upwards [section_valid_near s hz hq η,
    (tendsto_parabola (a, η)).eventually (hf.regular_near hz hq)] with d hd hu
  exact ⟨hu.pos, (hf.start _).trans (entry_parabola s hd),
    LocalFlow.trajectory_iff.mp hu.solves, hu.root, firstTime_early _ _⟩

/-- All maps below are defined by the original differential equation and
the first event, independently of any extension. -/
structure Good (s : Side) (δ : ℝ) (d : Data) : Prop where
  valid : Section.Valid s β level d
  flight : Exists s δ d
  timeSmooth : ContDiffAt ℝ ∞ (duration s δ) d
  terminalSmooth : ContDiffAt ℝ ∞ (terminal s δ) d
  incrementSmooth : ContDiffAt ℝ ∞ (increment s δ) d

theorem Good.fast_smooth (h : Good s δ d) (i : Fin 91) : ContDiffAt ℝ ∞ (fast s δ i) d := by
  cases s
  · exact h.terminalSmooth.snd.const_smul (highSign i.val)
  · exact h.terminalSmooth.fst.fst.const_smul (highSign i.val)

theorem Regular.integrated_smooth (h : Regular s δ Z (parabola d)) :
    ContDiffAt ℝ ∞ (fun w : Data => Arc.integrated β (ν s) (μ s) δ w.1
      (Z (parabola w)) (event s Z (parabola w))) d := by
  refine Arc.smooth_increment (ζ := Z ∘ parabola) (τ := event s Z ∘ parabola)
    β (ν s) (μ s) δ (h.eventSmooth.comp d smooth_parabola.contDiffAt) ?_ ?_
  · intro t _
    exact (h.smooth t).comp (f := fun v : Data × ℝ => (parabola v.1, v.2)) (d, t)
      ((smooth_parabola.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  · intro t ht
    exact (h.solves t ht).1

theorem good_near (s : Side) (δ : ℝ) (hz : a ∈ domain) (hq : 0 < Coordinates.sq a) (η : Pair) :
    ∀ᶠ d in 𝓝 ((0, a, η) : Data), Good s δ d := by
  obtain ⟨Z, hf⟩ := exists_family s δ hz hq η
  filter_upwards [section_valid_near s hz hq η,
    (tendsto_parabola (a, η)).eventually (hf.regular_near hz hq),
    eventually_eventually_nhds.mpr (hf.flight_near hz hq)] with d hv hr h
  refine ⟨hv, h.self_of_nhds.exists, ?_, ?_, ?_⟩
  · exact (hr.eventSmooth.comp d smooth_parabola.contDiffAt).congr_of_eventuallyEq
      (h.mono fun _ hw => hw.duration_eq)
  · exact (hr.endpoint_smooth.comp d smooth_parabola.contDiffAt).congr_of_eventuallyEq
      (h.mono fun _ hw => hw.terminal_eq)
  · exact hr.integrated_smooth.congr_of_eventuallyEq (h.mono fun _ hw => hw.increment_eq)

theorem smooth_of_pos (s : Side) (δ : ℝ) (hz : a ∈ domain) (hq : 0 < Coordinates.sq a)
    (η : Pair) : Good s δ (0, a, η) :=
  (good_near s δ hz hq η).self_of_nhds

theorem duration_smooth_of_pos (s : Side) (δ : ℝ) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) : ContDiffAt ℝ ∞ (duration s δ) (0, a, η) :=
  (smooth_of_pos s δ hz hq η).timeSmooth

theorem increment_smooth_of_pos (s : Side) (δ : ℝ) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) : ContDiffAt ℝ ∞ (increment s δ) (0, a, η) :=
  (smooth_of_pos s δ hz hq η).incrementSmooth

theorem fast_smooth_of_pos (s : Side) (δ : ℝ) (i : Fin 91) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) : ContDiffAt ℝ ∞ (fast s δ i) (0, a, η) :=
  (smooth_of_pos s δ hz hq η).fast_smooth i

theorem duration_quadratic (s : Side) (δ : ℝ) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) :
    ∃ R : Data → ℝ, ∀ᶠ d in 𝓝 ((0, a, η) : Data), ContDiffAt ℝ ∞ R d ∧
      duration s δ d = time d.2.1 + d.1 ^ 2 • R d := by
  obtain ⟨Z, hf⟩ := exists_family s δ hz hq η
  exact quadratic_exact (F := event s Z) (H := fun z : Coordinates.Point => time z.1)
    ((hf.regular_near hz hq).mono fun _ hu => hu.eventSmooth)
    ((hf.planar_near hz hq).mono fun _ hu => hu.event_eq)
    ((hf.flight_near hz hq).mono fun _ hu => hu.duration_eq)

theorem fast_quadratic (s : Side) (δ : ℝ) (i : Fin 91) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) :
    ∃ R : Data → Pair, ∀ᶠ d in 𝓝 ((0, a, η) : Data), ContDiffAt ℝ ∞ R d ∧
      fast s δ i d = returnMap i d.2.1 + d.1 ^ 2 • R d := by
  obtain ⟨Z, hf⟩ := exists_family s δ hz hq η
  refine quadratic_exact (F := signed s Z i) (H := fun z : Coordinates.Point => returnMap i z.1)
    ((hf.regular_near hz hq).mono fun _ hu => hu.signed_smooth i)
    ((hf.planar_near hz hq).mono fun _ hu => hu.signed_eq i) ?_
  filter_upwards [hf.flight_near hz hq] with d hd
  rw [fast, hd.terminal_eq]
  rfl

theorem duration_first_of_pos (s : Side) (δ : ℝ) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) :
    HasDerivAt (fun ε => duration s δ (ε, a, η)) 0 0 := by
  obtain ⟨R, hr⟩ := duration_quadratic s δ hz hq η
  exact quadratic_first (H := fun z : Coordinates.Point => time z.1) hr

theorem fast_first_of_pos (s : Side) (δ : ℝ) (i : Fin 91) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) :
    HasDerivAt (fun ε => fast s δ i (ε, a, η)) 0 0 := by
  obtain ⟨R, hr⟩ := fast_quadratic s δ i hz hq η
  exact quadratic_first (H := fun z : Coordinates.Point => returnMap i z.1) hr

theorem fast_smooth (s : Side) (δ : ℝ) (i : Fin 91) (h : Certificate.Section.InBox i full a.1 a.2)
    (η : Pair) : ContDiffAt ℝ ∞ (fast s δ i) (0, a, η) :=
  fast_smooth_of_pos s δ i h.x_pos (lt_trans (by norm_num) h.high_pair) η

theorem fast_first (s : Side) (δ : ℝ) (i : Fin 91) (h : Certificate.Section.InBox i full a.1 a.2)
    (η : Pair) : HasDerivAt (fun ε => fast s δ i (ε, a, η)) 0 0 :=
  fast_first_of_pos s δ i h.x_pos (lt_trans (by norm_num) h.high_pair) η

end Kirchhoff.Slow.Flight
