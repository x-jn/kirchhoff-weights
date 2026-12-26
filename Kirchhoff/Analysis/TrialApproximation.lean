module

public import Kirchhoff.Analysis.Clock
public import Kirchhoff.Analysis.GaussianMajorant
public import Kirchhoff.Cascade.Schedule
public import Kirchhoff.Cascade.ShortArcs
public import Kirchhoff.Cascade.Slots
public import Kirchhoff.Cascade.ZeroExtension

@[expose] public section

/-!
# Matched trial tables give a sequence of physical approximations

The passive estimates hold on every closed edge interval. The common threshold
precedes the choice of integer scale. After the injection is fixed, the same
envelope also controls an exponential weight at a positive radius independent
of the truncation.
-/

noncomputable section

set_option linter.concreteInstances false

namespace Kirchhoff.Cascade.Trial

open Gluing Set Filter Terminal
open scoped Topology

/-- Section data for one finite truncation. -/
structure ArcTable (N : ℕ) (w : ℕ → ℕ) where
  data : Data N w Pair
  x : Table N w Pair
  τ : Node N w → ℝ
  C : Node N w → Correction (Mode N)

namespace ArcTable

variable {N J : ℕ} {w : ℕ → ℕ} {a r U α l u β E : ℝ} {e : Label ↪ ℕ}

def plan (A : ArcTable N w) (e : Label ↪ ℕ) (r a : ℝ) : Schedule (Mode N) :=
  schedule (fun i => freq (e i.val)) A.x (fun j => r * a ^ j) A.τ A.C

/-- The finite matching and section bounds needed from the trial construction. -/
structure Fits [Growth] (A : ArcTable N w) (e : Label ↪ ℕ) (r a α : ℝ) (J : ℕ) (l u β E : ℝ) : Prop where
  box : A.x ∈ A.data.box
  radii : A.data.R = Cascade.R α J
  durations : ∀ s t, Step s t → A.τ s ∈ Icc l u
  initial : let P := A.plan e r a
            0 < margin β E P.B P.G (P.omitIndex 0) (P.y 0)
  matched : ∀ k < (A.plan e r a).steps, (A.plan e r a).MatchedAt β E k

/-- No edge is present when the terminal generation is zero. -/
def empty [Growth] (w : ℕ → ℕ) (α : ℝ) (J : ℕ) : ArcTable 0 w where
  data := ⟨0, 0, 0, α, Cascade.R α J, 0, 0⟩
  x := 0
  τ := 0
  C s := Fin.elim0 s.1

theorem empty_fits [Growth] (hE : 0 < E) :
    (empty w α J).Fits e r a α J l u β E := by
  refine ⟨⟨fun s => Fin.elim0 s.1, fun s => Fin.elim0 s.1,
    fun s => Fin.elim0 s.1, fun s => Fin.elim0 s.1⟩, rfl, fun s => Fin.elim0 s.1, ?_, ?_⟩
  · have h0 : (empty w α J).x = 0 := rfl
    simp [plan, schedule, margin, Modal.Mark.margin, Schedule.B, Schedule.G,
      Gluing.offset, h0, descend, hE]
  · intro k hk
    simp [plan] at hk

private theorem coordinates {p : Pair} {c : ℝ} (hp : ‖p‖ ≤ c) : |p.1| ≤ c ∧ |p.2| ≤ c := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hp

variable {A : ArcTable N w}

theorem Fits.terminal [Growth] (h : A.Fits e r a α J l u β E) (i : Mode N) (hi : i.val.1 < N) :
    let P := A.plan e r a
    ‖P.y P.steps i‖ ≤ Cascade.R α J i.val.1 := by
  rw [← h.radii]
  exact schedule_terminal_bound _ A.x _ A.τ A.C h.box i hi

private theorem offset_le [Growth] {f : Mode N → ℝ} (hα : 0 < α)
    (hf : ∀ i : Mode N, i.val.1 < N → |f i| ≤ Cascade.R α J i.val.1) :
    Gluing.offset (fun i => i.val.1) N f ≤ 2 * ∑' l, Cascade.R α J l ^ 2 := by
  have hs : Summable (fun l => Cascade.R α J l ^ 2) := by
    simpa using Gaussian.summable_tail hα J 0
  refine le_trans ?_ (ShortArcs.sum_all_labels hs (fun _ => sq_nonneg _) (Finset.univ : Finset (Mode N)))
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i hi
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hf i hi) 2
  · exact sq_nonneg _

theorem Fits.offsets [Growth] (h : A.Fits e r a α J l u β E) (hα : 0 < α)
    (hs : 2 * (∑' l, Cascade.R α J l ^ 2) ≤ β / 2) :
    let P := A.plan e r a
    P.B ≤ β / 2 ∧ P.G ≤ β / 2 := by
  let P := A.plan e r a
  exact ⟨(offset_le (f := fun i => (P.y P.steps i).1) hα
    (fun i hi => (coordinates (h.terminal i hi)).1)).trans hs,
    (offset_le (f := fun i => (P.y P.steps i).2) hα
    (fun i hi => (coordinates (h.terminal i hi)).2)).trans hs⟩

/-- Both the terminal offsets and the input to the passive energy estimate
are controlled uniformly in the number of labels and the rounding scale. -/
structure Small [Growth] (α a β U u : ℝ) (J : ℕ) : Prop where
  mass : 2 * (∑' l, Cascade.R α J l ^ 2) ≤ β / 2
  weighted : (β + 2 + 2) * ((1 + U^2) * (2 *
    ∑' l, (1 + a ^ (2*l)) * Cascade.R α J l ^ 2)) *
    Real.exp (ShortArcs.K (β/2) 2 (U*a) * u) < 1

theorem eventually_small [Growth] (hα : 0 < α) (ha : 0 < a) (hβ : 0 < β) (U u : ℝ) :
    ∀ᶠ J : ℕ in atTop, Small α a β U u J := by
  have ht := (Gaussian.weighted_R_sq_tendsto hα zero_lt_one).const_mul (2 : ℝ)
  have hw := ((((Gaussian.W_tendsto hα ha).const_mul (2 : ℝ)).const_mul
    (1+U^2)).const_mul (β+2+2)).mul_const (Real.exp (ShortArcs.K (β/2) 2 (U*a) * u))
  simp only [one_pow, one_mul, mul_zero] at ht
  simp only [mul_zero, zero_mul] at hw
  filter_upwards [ht.eventually_le_const (half_pos hβ),
    hw.eventually_lt_const zero_lt_one] with J h₁ h₂
  exact ⟨h₁, h₂⟩

def amplification (β U a u : ℝ) : ℝ :=
  1 + 2 * ShortArcs.growth (β/2) β 2 (U*a) u

theorem amplification_ge (β U a u : ℝ) : 1 ≤ amplification β U a u := by
  rw [amplification]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

private theorem scale_bound (ha : 1 < a) (hr : 0 < r) (hU : 0 < U)
    (hu : ∀ i, freq (e i) ≤ U * (r * a^i.1)) (j : ℕ) (i : Label) :
    |freq (e i) / (r * a ^ j)| ≤ U * a ^ i.1 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hf : 0 ≤ freq (e i) := by unfold freq; positivity
  rw [abs_of_nonneg (div_nonneg hf (by positivity)), div_le_iff₀ (by positivity)]
  refine (hu i).trans ?_
  calc
    _ = U * a ^ i.1 * r := by ring
    _ ≤ U * a ^ i.1 * r * a ^ j :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha.le)
    _ = _ := mul_assoc ..

private theorem active_scale (ha : 1 < a) (hr : 0 < r) (hU : 0 < U)
    (hu : ∀ i, freq (e i) ≤ U * (r * a^i.1)) {m : ℕ} {i : Label}
    (hi : i ∈ activeAt m) : |freq (e i) / (r * a ^ (m/4))| ≤ U * a := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hf : 0 ≤ freq (e i) := by unfold freq; positivity
  rw [abs_of_nonneg (div_nonneg hf (by positivity)), div_le_iff₀ (by positivity)]
  refine (hu i).trans ?_
  rcases mem_active_generation hi with h | h
  · rw [h, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ha.le) hU.le
  · rw [h, pow_succ]
    exact le_of_eq (by ring)

theorem Fits.passive_input [Growth] (h : A.Fits e r a α J l u β E)
    (s : Node N w) (i : Mode N) (hi : i.val ∉ activeAt (edge s)) :
    let z := (A.plan e r a).state β E (stamp s)
    |z.1 i| ≤ Cascade.R α J i.val.1 ∧ |z.2 i| ≤ Cascade.R α J i.val.1 := by
  have hne : i ≠ markMode s := by
    rintro rfl
    exact hi (omitted_active s)
  apply coordinates (p := slot ((A.plan e r a).state β E (stamp s)) i)
  rw [plan, schedule_state _ _ _ _ _ h.box, slot_restore _ _ _ _ _ hne, ← h.radii]
  exact A.data.passive h.box s i hi

theorem Fits.energy [Growth] (h : A.Fits e r a α J l u β E)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (hα : 0 < α) (hs : Small α a β U u J) {s t : Node N w} (hst : Step s t) :
    let P := A.plan e r a
    Modal.energy (β - P.B) (P.state β E (stamp s)) ≤ 2 := by
  let P := A.plan e r a
  have hB : P.B ≤ β / 2 := (h.offsets hα hs.mass).1
  have hG : P.G ≤ β / 2 := (h.offsets hα hs.mass).2
  change Modal.energy (β - P.B) (P.state β E (stamp s)) ≤ 2
  rw [← (P.assemble h.initial h.matched hst.stamp_lt.le).2, P.energy_eq h.initial]
  have hB' : P.B ≤ 1 / 4 := by linarith [hβ.2]
  nlinarith [hE.2, hβ.2, mul_le_mul hβ.2 hB' P.B_nonneg (by norm_num), sq_nonneg P.B]

/-- Individual frequency-independent growth on a short arc. The trial
coordinates use the product norm, and the dynamical estimate uses the
Euclidean norm on pairs. -/
private theorem passive_growth [Growth] {b t : ℝ} {z : Modal.State (Mode N)}
    {ρ : Mode N → ℝ} {P : Finset (Mode N)}
    (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) (hs : Small α a β U u J)
    (hb : β / 2 ≤ b) (hbβ : b ≤ β) (he : Modal.energy b z ≤ 2)
    (hρ : ∀ i ∈ P, |ρ i| ≤ U * a ^ i.val.1) (hH : ∀ i ∉ P, |ρ i| ≤ U * a)
    (hc : ∀ i ∈ P, |z.1 i| ≤ Cascade.R α J i.val.1 ∧ |z.2 i| ≤ Cascade.R α J i.val.1)
    (i : Mode N) (hi : i ∈ P) (ht : t ∈ Icc 0 u) :
    ‖ShortArcs.pair (Modal.flow b ρ z t) i‖ ≤
      amplification β U a u * Cascade.R α J i.val.1 := by
  have h₁ := ShortArcs.initial_W_bound (r := fun i : Mode N => Cascade.R α J i.val.1)
    ((half_pos hβ).le.trans hb) hbβ he P ρ hc
  have h₂ := ShortArcs.weighted_input (j₀ := J) ha hα hρ
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hw := lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₃
    (Real.exp_pos (ShortArcs.K (β/2) 2 (U*a) * u)).le) hs.weighted
  have hr := Gaussian.radius_pos α J i.val.1
  have hp : ‖ShortArcs.pair z i‖ ≤ 2 * Cascade.R α J i.val.1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [ShortArcs.pair_sq]
    have hx := pow_le_pow_left₀ (abs_nonneg _) (hc i hi).1 2
    have hv := pow_le_pow_left₀ (abs_nonneg _) (hc i hi).2 2
    rw [sq_abs] at hx hv
    nlinarith [sq_nonneg (Cascade.R α J i.val.1)]
  refine (ShortArcs.pair_bound (half_pos hβ) hb hbβ he hH hw i hp ht).trans ?_
  unfold amplification
  linarith

theorem Fits.arc_passive [Growth] (h : A.Fits e r a α J l u β E)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hr : 0 < r) (hU : 0 < U) (hu : ∀ i, freq (e i) ≤ U * (r * a^i.1))
    (hα : 0 < α) (hs : Small α a β U u J) {s t : Node N w} (hst : Step s t)
    (i : Mode N) (hi : i.val ∉ activeAt (edge s)) {d : ℝ} (hd : d ∈ Icc 0 (A.τ s)) :
    let z := (A.plan e r a).arc β E (stamp s) d
    |z.1 i| ≤ amplification β U a u * Cascade.R α J i.val.1 ∧
    |z.2 i| ≤ amplification β U a u * Cascade.R α J i.val.1 := by
  let P := A.plan e r a
  let F := Finset.univ.filter (fun i : Mode N => i.val ∉ activeAt (edge s))
  have hb : β / 2 ≤ β - P.B := by
    have hB : P.B ≤ β / 2 := (h.offsets hα hs.mass).1
    linarith
  have hρ : ∀ i ∈ F, |P.scaled (stamp s) i| ≤ U * a ^ i.val.1 := by
    intro j _
    unfold P plan
    rw [schedule_scaled _ _ _ _ _ hst]
    exact scale_bound ha hr hU hu (gen s) j.val
  have hH : ∀ i ∉ F, |P.scaled (stamp s) i| ≤ U * a := by
    intro j hj
    simp [F] at hj
    unfold P plan
    rw [schedule_scaled _ _ _ _ _ hst]
    exact active_scale ha hr hU hu hj
  have hd' : d ∈ Icc 0 u := ⟨hd.1, hd.2.trans (h.durations s t hst).2⟩
  have hg := passive_growth (zero_lt_one.trans ha) hα hβ.1 hs hb
    (sub_le_self _ P.B_nonneg) (h.energy hβ hE hα hs hst) hρ hH
    (fun j hj => h.passive_input s j (Finset.mem_filter.mp hj).2) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hd'
  exact ShortArcs.pair_coords hg

section Intervals

variable [Growth] (h : A.Fits e r a α J l u β E)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1)
    (ha : 1 < a) (hr : 0 < r) (hU : 0 < U) (hu : ∀ i, freq (e i) ≤ U * (r * a^i.1))
    (hα : 0 < α) (hs : Small α a β U u J)

include h hβ hE ha hr hU hu hα hs

/-- The exact global trajectory satisfies the passive cap through the end
of every step, including steps abutting a change of chart. -/
theorem Fits.step_passive {s t : Node N w} (hst : Step s t) {v : ℝ}
    (hv : v ∈ Icc ((A.plan e r a).time (stamp s)) ((A.plan e r a).time (stamp t)))
    (i : Mode N) (hi : i.val ∉ activeAt (edge s)) :
    let z := (A.plan e r a).solution β E v
    let c := GaussianMajorant.A e (amplification β U a u) α J (e i.val)
    |z.1 i| ≤ c ∧ |z.2 i| ≤ c := by
  let P := A.plan e r a
  let d := (v - P.time (stamp s)) * P.scale (stamp s)
  have ha0 := zero_lt_one.trans ha
  have hpos : 0 < P.scale (stamp s) := by
    unfold P plan
    rw [schedule_scale _ _ _ _ _ hst]
    positivity
  have hd : d ∈ Icc 0 (A.τ s) := by
    refine ⟨mul_nonneg (sub_nonneg.mpr hv.1) hpos.le, ?_⟩
    rw [hst.stamp_eq, Schedule.time_succ] at hv
    rw [← schedule_duration (fun i => freq (e i.val)) A.x (fun j => r * a ^ j) A.τ A.C hst]
    exact (le_div_iff₀ hpos).mp (sub_le_iff_le_add'.mpr hv.2)
  have he : P.solution β E v = P.arc β E (stamp s) d := by
    rw [← P.all_arcs h.initial h.matched hst.stamp_lt d]
    unfold d
    rw [mul_div_cancel_right₀ _ hpos.ne', add_sub_cancel]
  dsimp only
  rw [he, GaussianMajorant.on_label]
  exact h.arc_passive hβ hE ha hr hU hu hα hs hst i hi hd

theorem Fits.generation_passive {j : ℕ} (hj : j < N) {t : ℝ}
    (ht : t ∈ Icc (Duration.start (genDuration w (A.plan e r a)) j)
      (Duration.start (genDuration w (A.plan e r a)) (j+1)))
    (i : Mode N) (hi : i.val.1 ≠ j) (hi' : i.val.1 ≠ j+1) :
    let z := (A.plan e r a).solution β E t
    let c := GaussianMajorant.A e (amplification β U a u) α J (e i.val)
    |z.1 i| ≤ c ∧ |z.2 i| ≤ c := by
  let P := A.plan e r a
  obtain ⟨s, v, hsv, hg, htv⟩ := Clock.step_cover (w := w)
    (dt := fun _ k => P.duration k / P.scale k) hj ht
  apply h.step_passive hβ hE ha hr hU hu hα hs hsv htv i
  intro hmem
  have hgen : i.val.1 = gen s ∨ i.val.1 = gen s+1 := mem_active_generation hmem
  rw [hg] at hgen
  exact hgen.elim hi hi'

theorem Fits.edge_passive {j : ℕ} (hj : j < N) {q : Fin 4} {t : ℝ}
    (ht : let P := A.plan e r a
          let d := genDuration w P
          let D := Clock.edge w (fun _ k => P.duration k / P.scale k) N
          t ∈ Icc (Approximation.edgeStart d D j q)
            (Approximation.edgeStart d D j q + D j q))
    (n : ℕ) (hn : n ∉ (activeAt (4*j+q.val)).map e) :
    let P := A.plan e r a
    let c := GaussianMajorant.A e (amplification β U a u) α J n
    |ZeroExtension.X e β E P t n| ≤ c ∧ |ZeroExtension.V e β E P t n| ≤ c := by
  let P := A.plan e r a
  by_cases hmem : n ∈ Set.range (Frequencies.finiteIndex e N)
  · obtain ⟨i, rfl⟩ := hmem
    obtain ⟨s, v, hsv, hg, htv⟩ := Clock.step_cover_edge (r := q) (w := w)
      (dt := fun _ k => P.duration k / P.scale k) hj ht
    have hi : i.val ∉ activeAt (edge s) := by
      rw [hg]
      exact fun hi => hn (Finset.mem_map.mpr ⟨i.val, hi, rfl⟩)
    simp only [ZeroExtension.X, ZeroExtension.V, Frequencies.fill_apply]
    exact h.step_passive hβ hE ha hr hU hu hα hs hsv htv i hi
  · have hC := zero_le_one.trans (amplification_ge β U a u)
    have hn' := GaussianMajorant.nonneg e hC α J n
    simp only [ZeroExtension.X, ZeroExtension.V, Frequencies.fill_off _ _ hmem, abs_zero]
    exact ⟨hn', hn'⟩

end Intervals

theorem Fits.physical_time [Growth] (h : A.Fits e r a α J l u β E)
    (ha : 1 < a) (hr : 0 < r) :
    let P := A.plan e r a
    ∀ m, m < 4*N → ∀ k, k < Trial.length w m →
      P.duration (Trial.offset w m + k) / P.scale (Trial.offset w m + k) ∈
        Icc (l / (r*a^(m/4))) (u / (r*a^(m/4))) := by
  apply Clock.step_bound_of_trial (τ := (A.plan e r a).duration)
    (σ := (A.plan e r a).scale) ha hr
  · intro s t hst
    rw [plan, schedule_duration _ _ _ _ _ hst]
    exact h.durations s t hst
  · intro s t hst
    rw [plan, schedule_scale _ _ _ _ _ hst]

theorem Fits.terminal_cap [Growth] (h : A.Fits e r a α J l u β E)
    (U : ℝ) (i : Mode N) (hi : i.val.1 < N) :
    let P := A.plan e r a
    let c := GaussianMajorant.A e (amplification β U a u) α J (e i.val)
    |(P.y P.steps i).1| ≤ c ∧ |(P.y P.steps i).2| ≤ c := by
  dsimp only
  rw [GaussianMajorant.on_label]
  exact coordinates ((h.terminal i hi).trans
    (le_mul_of_one_le_left (Gaussian.radius_pos _ _ _).le (amplification_ge ..)))

/-- The threshold is independent of the number of generations, the
integer frequency scale, and the chosen admissible matching data. For each
fixed scale the resulting envelope has a single Gevrey radius. -/
theorem eventually_approximation [Growth] [Speed a]
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1<a) (hU : 0<U)
    (hα : 0<α) (hl : 0<l) (hlu : l ≤ u) (C : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ w : ℕ → ℕ,
      (∀ m, w m ∈ Icc (Waiting.base J m) (Waiting.base J m + C)) →
      ∀ r : ℝ, 0<r → ∀ e : Label ↪ ℕ, (∀ i, freq (e i) ≤ U * (r * a^i.1)) →
      (∀ N, 0 < N → ∃ A : ArcTable N w, A.Fits e r a α J l u β E) →
      ∃ (P : Terminal.Approximation β E) (dt : ℕ → ℕ → ℝ),
        P.slot = Frequencies.slot e ∧
        P.lo = Clock.lower J a r l ∧ P.hi = Clock.upper J C a r u ∧
        (∀ N m, m < 4*N → ∀ k, k < Trial.length w m →
          dt N (Trial.offset w m + k) ∈ Icc (l / (r*a^(m/4))) (u / (r*a^(m/4)))) ∧
        P.d = Clock.duration w dt ∧
        (∃ ρ : ℝ, 0 < ρ ∧ Summable (fun n =>
          Real.exp (2 * ρ * freq n ^ (1 / (3 : ℝ) : ℝ)) * P.A n ^ 2)) ∧
        ∀ N j, j < N → ∀ i : Fin 4,
          ∀ t ∈ Icc (Terminal.Approximation.edgeStart (P.d N) (Clock.edge w dt N) j i)
            (Terminal.Approximation.edgeStart (P.d N) (Clock.edge w dt N) j i + Clock.edge w dt N j i),
            ∀ n ∉ (activeAt (4*j+i.val)).map e, |P.X N t n| ≤ P.A n ∧ |P.V N t n| ≤ P.A n := by
  let D := amplification β U a u
  have hD : 0 ≤ D := zero_le_one.trans (amplification_ge ..)
  have ha0 := zero_lt_one.trans ha
  filter_upwards [eventually_ge_atTop 1, eventually_small hα ha0 hβ.1 U u,
    GaussianMajorant.small hα hE.1 D, GaussianMajorant.small hα hβ.1 D]
    with J hJ hs he hb w hw r hr e hu hfit
  have hfit' : ∀ N, ∃ A : ArcTable N w, A.Fits e r a α J l u β E := by
    rintro (_ | N)
    · exact ⟨empty w α J, empty_fits hE.1⟩
    · exact hfit _ (Nat.succ_pos N)
  choose A hA using hfit'
  let P := fun N => (A N).plan e r a
  let dt := fun N k => (P N).duration k / (P N).scale k
  have hdt (N : ℕ) : ∀ m, m < 4*N → ∀ k, k < Trial.length w m →
      dt N (Trial.offset w m + k) ∈ Icc (l / (r*a^(m/4))) (u / (r*a^(m/4))) :=
    (hA N).physical_time ha hr
  have hupper (i : Label) : freq (e i) ≤ U * r * a ^ i.1 := by
    rw [mul_assoc]
    exact hu i
  have hb' : (∑' n, GaussianMajorant.A e D α J n ^ 2) ≤ β / 2 := by
    linarith [hb e, hβ.1]
  let Q := ZeroExtension.approximation β E hβ hE e P (Clock.duration w dt)
    (Clock.lower J a r l) (Clock.upper J C a r u) (GaussianMajorant.A e D α J)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun N => schedule_last (fun i => freq (e i.val)) (A N).x (fun j => r * a^j)
      (A N).τ (A N).C)
    (fun N => (hA N).initial) (fun N => (hA N).matched)
    (Clock.lower_pos hJ ha hr hl) (Clock.upper_summable hJ ha C r u)
    (fun N _ hj => Clock.bounds hJ ha hr hl hlu hw (hdt N) hj)
    (fun _ _ hj => Clock.duration_zero hj)
    (fun N => genDuration_start w (P N) le_rfl)
    (GaussianMajorant.nonneg e hD α J)
    (GaussianMajorant.rapid e hD hα ha0 (mul_nonneg hU.le hr.le) hupper J)
    (he e) hb'
    (fun N _ hj _ ht => (hA N).generation_passive hβ hE ha hr hU hu hα hs hj ht)
    (fun N => (hA N).terminal_cap U)
  have hg := GaussianMajorant.gevrey e D hα ha (mul_pos hU hr) hupper J
  refine ⟨Q, dt, rfl, rfl, rfl, hdt, rfl, hg, ?_⟩
  intro N j hj i t ht n hn
  exact (hA N).edge_passive hβ hE ha hr hU hu hα hs hj (q := i) ht n hn

end ArcTable
end Kirchhoff.Cascade.Trial
