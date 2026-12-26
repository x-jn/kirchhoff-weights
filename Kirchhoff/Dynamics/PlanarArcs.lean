module

public import Kirchhoff.Dynamics.Planar
public import Kirchhoff.Dynamics.Transverse

@[expose] public section

noncomputable section
open Filter Topology Metric BoundedContinuousFunction Set
open scoped ContDiff

namespace Kirchhoff.Planar

set_option maxRecDepth 4096

open Certificate Certificate.Symbolic Itinerary

/-!
# Transverse planar connections between prescribed words

The sequence graph selects a signed physical return at each hit. The same
orbit satisfies the nonlinear section equations on the whole line. We work
on open rectangles, using the strict margin at the images of the compact
boxes. Thus the implicit curves solve those same return equations locally.
-/

variable {h : Nearby.Freq} {p : ℤ → Node} {a b : ℤ → Plane}
  {F : SectionMap} {σ τ : ℤ → Word}

/-- One smooth branch for each signed high-mode return. -/
def branch (i : Node) (w : Nearby.Freq × Plane) : Plane :=
  Nearby.returnMap w.1 i w.2

/-- An open set in frequency and section variables. -/
def tube (i : Node) : Set (Nearby.Freq × Plane) :=
  {w | 0 < w.1 0 ∧ ‖coords i w.2‖ < Section.radius}

theorem tube_open (i : Node) : IsOpen (tube i) := by
  have h₁ : IsOpen {w : Nearby.Freq × Plane | 0 < w.1 0} :=
    isOpen_lt continuous_const ((continuous_apply (0 : Fin 2)).comp continuous_fst)
  have h₂ : IsOpen {w : Nearby.Freq × Plane | ‖coords i w.2‖ < Section.radius} :=
    isOpen_lt ((coords_smooth i).continuous.comp continuous_snd).norm continuous_const
  exact h₁.inter h₂

theorem tube_box {i : Node} {z : Plane} (hz : (h,z) ∈ tube i) :
    Section.InBox i true z.1 z.2 := by
  simpa only [chart_coords] using chart_inBox (i := i) (z := coords i z) hz.2.le

theorem branch_smooth (i : Node) : ContDiffOn ℝ ∞ (branch i) (tube i) := by
  rintro ⟨w,z⟩ hz
  exact (Nearby.returnMap_smooth hz.1 (tube_box hz)).contDiffWithinAt

theorem branch_phase {i : Node} {z : Plane} (hz : (h,z) ∈ tube i) (v : Plane) :
    fderiv ℝ (branch i) (h,z) (0,v) = fderiv ℝ (Nearby.returnMap h i) z v := by
  have hd := (((branch_smooth i).contDiffAt ((tube_open i).mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right h z)
  have he : fderiv ℝ (Nearby.returnMap h i) z = _ := hd.fderiv
  rw [he]
  rfl

theorem section_bounded (ha : SectionOrbit F p a) : ∃ B : ℝ, ∀ n, ‖a n‖ ≤ B := by
  have hb (i : Node) := (isCompact_closedBall (0 : Plane)
    Section.radius).exists_bound_of_continuousOn (chart_smooth i).continuous.continuousOn
  choose B hB using hb
  obtain ⟨C, hC⟩ := (Set.finite_range B).bddAbove
  refine ⟨C, fun n => ?_⟩
  have h1 := hB (p n) (coords (p n) (a n)) (by simpa [mem_closedBall] using ha.1 n)
  rw [chart_coords] at h1
  exact h1.trans (hC (Set.mem_range_self _))

def sectionPath (ha : SectionOrbit F p a) : Transverse.Path :=
  ofNormedAddCommGroupDiscrete a (section_bounded ha).choose (section_bounded ha).choose_spec

@[simp] theorem sectionPath_apply (ha : SectionOrbit F p a) (n : ℤ) :
    sectionPath ha n = a n := rfl

theorem closure_hits (hh : 0 < h 0) {η : ℝ} (hη : 0 < η)
    (ha : ∀ n, ‖coords (p n) (a n)‖ ≤ Section.radius - η) (i : Node) :
    closure ((fun n => (h,a n)) '' {n | p n = i}) ⊆ tube i := by
  let S : Set (Nearby.Freq × Plane) :=
    {w | w.1 = h ∧ ‖coords i w.2‖ ≤ Section.radius - η}
  have hs : IsClosed S :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le ((coords_smooth i).continuous.comp continuous_snd).norm continuous_const)
  have hi : (fun n => (h,a n)) '' {n | p n = i} ⊆ S := by
    rintro _ ⟨n, hn, rfl⟩
    change p n = i at hn
    exact ⟨rfl, hn ▸ ha n⟩
  intro w hw
  obtain ⟨he, hz⟩ := closure_minimal hi hs hw
  exact ⟨by rw [he]; exact hh, hz.trans_lt (sub_lt_self _ hη)⟩


/-- Open neighborhoods for the return branches and bounded linear inverse
give stable and unstable nonlinear arcs at every hit. -/
theorem Tested.crosses_margin (ht : Tested (Nearby.returnMap h)) (hh : ∀ j, 0 < h j)
    (hp : Itinerary.Path p) (ha : SectionOrbit (Nearby.returnMap h) p a)
    {η : ℝ} (hη : 0 < η) (hm : ∀ n, ‖coords (p n) (a n)‖ ≤ Section.radius - η)
    (k : ℤ) :
    Transverse.Crosses (fun n => Nearby.returnMap h (p n)) (sectionPath ha) k := by
  have hs (n : ℤ) : (h,a n) ∈ tube (p n) := ⟨hh 0, (hm n).trans_lt (sub_lt_self _ hη)⟩
  exact Transverse.crosses_local (x := sectionPath ha) (c := p) (p := h)
    branch_smooth tube_open (closure_hits (hh 0) hη hm) ha.2
    (fun n => branch_phase (hs n)) (fun n => area hh _ _ (ha.inBox n))
    (ht.unweighted hp ha) k

/-- A two-sided section orbit and transverse arcs tracking the chosen
endpoints. The switch precedes the zeroth word on the right. -/
structure Connection (F : SectionMap) (σ τ : ℤ → Word) (a b : ℤ → Plane)
    (z : Transverse.Path) : Prop where
  left : SectionOrbit F (labels σ) a
  right : SectionOrbit F (labels τ) b
  orbit : SectionOrbit F (splice (labels σ) (labels τ)) z
  left_bound : ∀ d : ℕ, dist (z (-1-d)) (a (-1-d)) ≤
    frameCost * (2 * Section.radius * Table.rate ^ d)
  right_bound : ∀ d : ℕ, dist (z d) (b d) ≤ frameCost * (2 * Section.radius * Table.rate ^ d)
  arcs : ∀ k, Transverse.Crosses (fun n => F (splice (labels σ) (labels τ) n)) z k


private theorem tail_zero :
    Tendsto (fun d : ℕ => frameCost * (2 * Section.radius * Table.rate ^ d))
      atTop (𝓝 0) := by
  have ht := geometric_bound_tendsto (γ := Table.rate) (by norm_num [Table.rate])
    (by norm_num [Table.rate]) Section.radius
  simpa only [mul_zero] using ht.const_mul frameCost

variable {z : Transverse.Path}

theorem Connection.left_limit (hz : Connection F σ τ a b z) :
    Tendsto (fun n => z n - a n) atBot (𝓝 0) := by
  have ht : Tendsto (fun n : ℤ => (-1-n).toNat) atBot atTop := by
    apply Filter.tendsto_atTop.mpr
    intro d
    filter_upwards [eventually_le_atBot (-(d : ℤ)-1)] with n hn
    omega
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ (tail_zero.comp ht)
  filter_upwards [eventually_lt_atBot (0 : ℤ)] with n hn
  have hb := hz.left_bound (-1-n).toNat
  rw [show (-1 : ℤ) - ↑(-1-n).toNat = n by omega, dist_eq_norm] at hb
  exact hb

theorem Connection.right_limit (hz : Connection F σ τ a b z) :
    Tendsto (fun n => z n - b n) atTop (𝓝 0) := by
  have ht : Tendsto Int.toNat atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro d
    filter_upwards [eventually_ge_atTop (d : ℤ)] with n hn
    omega
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ (tail_zero.comp ht)
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with n hn
  have hb := hz.right_bound n.toNat
  rw [Int.toNat_of_nonneg hn, dist_eq_norm] at hb
  exact hb

/-- At the common mark the forward curve follows the right word sequence
and the backward curve follows the left word sequence. Their two section
derivatives have determinant one. -/
theorem Connection.crossing (hz : Connection F σ τ a b z) :
    ∃ (s u : Plane) (q w : ℝ → Transverse.Path),
      Hyperbolic.wedge s u = 1 ∧ Transverse.Curve z 0 s q ∧ Transverse.Curve z 0 u w ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        (∀ n : ℤ, 0 ≤ n → q t (n+1) = F (labels τ n) (q t n)) ∧
        (∀ n : ℤ, n < 0 → w t (n+1) = F (labels σ n) (w t n)) ∧
        Tendsto (fun n => q t n - b n) atTop (𝓝 0) ∧
        Tendsto (fun n => w t n - a n) atBot (𝓝 0) := by
  obtain ⟨s, u, q, w, hw, hq, hw', ht⟩ :=
    (hz.arcs 0).asymptotic hz.left_limit hz.right_limit
  refine ⟨s, u, q, w, hw, hq, hw', ?_⟩
  filter_upwards [ht] with t h
  refine ⟨fun n hn => ?_, fun n hn => ?_, h.2.2⟩
  · simpa only [splice, ite_eq_right (not_lt.mpr hn)] using h.1 n hn
  · simpa only [splice, ite_eq_left hn] using h.2.1 n hn

theorem Connection.of_arcs (ht : Tested F)
    (ha : SectionOrbit F (labels σ) a) (hb : SectionOrbit F (labels τ) b)
    (hz : SectionOrbit F (splice (labels σ) (labels τ)) z)
    (hc : ∀ k, Transverse.Crosses (fun n => F (splice (labels σ) (labels τ) n)) z k) :
    Connection F σ τ a b z := by
  refine ⟨ha, hb, hz, ?_, ?_, hc⟩
  · intro d
    exact ht.locality (path_splice σ τ) hz ha _ _ (fun j _ hj => ite_eq_left (by omega))
  · intro d
    exact ht.locality (path_splice σ τ) hz hb _ _ (fun j hj _ => ite_eq_right (by omega))

/-- The hit count in one positive period of a word sequence. -/
def hitPeriod (σ : ℤ → Word) (m : ℤ) : ℕ := (start σ m).toNat

theorem hitPeriod_pos {m : ℤ} (hm : 0 < m) : 0 < hitPeriod σ m := by
  have hh := start_strictMono σ hm
  rw [start_zero] at hh
  unfold hitPeriod
  omega

theorem hitPeriod_cast {m : ℤ} (hm : 0 < m) : (hitPeriod σ m : ℤ) = start σ m := by
  have hh := start_strictMono σ hm
  rw [start_zero] at hh
  exact Int.toNat_of_nonneg hh.le

/-- Hyperbolicity is stated for the full elementary return product of the
specified period, whether or not it is minimal. -/
structure PeriodicSaddle (F : SectionMap) (σ : ℤ → Word) (m : ℤ) (a : ℤ → Plane) : Prop where
  positive : 0 < m
  code : Function.Periodic σ m
  orbit : SectionOrbit F (labels σ) a
  periodic : Function.Periodic a (start σ m)
  saddle : Hyperbolic.Saddle (Hyperbolic.advance (linear F (labels σ) a) (hitPeriod σ m))

theorem Tested.periodic_saddle (ht : Tested F) (hd : ConservesArea F)
    {m : ℤ} (hm : 0 < m) (hσ : Function.Periodic σ m)
    (ha : SectionOrbit F (labels σ) a) :
    PeriodicSaddle F σ m a := by
  have hp := path_labels σ
  have hper := periodic_labels hσ
  exact ⟨hm, hσ, ha, ht.periodic hp ha hper, ht.saddle hd hp ha (hitPeriod_pos hm)
    (by rw [hitPeriod_cast hm]; exact hper)⟩


theorem Tested.crosses (ht : Tested (Nearby.returnMap h)) (hh : ∀ j, 0 < h j)
    (hp : Itinerary.Path p) (ha : SectionOrbit (Nearby.returnMap h) p a) (k : ℤ) :
    Transverse.Crosses (fun n => Nearby.returnMap h (p n)) (sectionPath ha) k := by
  obtain ⟨η, hη, hm⟩ := ht.interior
  exact ht.crosses_margin hh hp ha hη (hm hp ha) k

/-- Join any two prescribed endpoint orbits at their marked word origins. -/
theorem Tested.connect (ht : Tested (Nearby.returnMap h)) (hh : ∀ j, 0 < h j)
    (ha : SectionOrbit (Nearby.returnMap h) (labels σ) a)
    (hb : SectionOrbit (Nearby.returnMap h) (labels τ) b) :
    ∃ z, Connection (Nearby.returnMap h) σ τ a b z := by
  obtain ⟨w, hw, _⟩ := ht.unique (path_splice σ τ)
  exact ⟨sectionPath hw, Connection.of_arcs ht ha hb hw (ht.crosses hh (path_splice σ τ) hw)⟩

/-- Every ordered pair of periodic codes can be joined in both directions,
using exactly the same two chosen endpoint orbits in the two connections. -/
theorem Tested.both_directions (ht : Tested (Nearby.returnMap h)) (hh : ∀ j, 0 < h j)
    {m n : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hσ : Function.Periodic σ m) (hτ : Function.Periodic τ n) :
    ∃ (a b : ℤ → Plane) (z w : Transverse.Path),
      PeriodicSaddle (Nearby.returnMap h) σ m a ∧
      PeriodicSaddle (Nearby.returnMap h) τ n b ∧
      Connection (Nearby.returnMap h) σ τ a b z ∧
      Connection (Nearby.returnMap h) τ σ b a w := by
  obtain ⟨a, ha, _⟩ := ht.unique (path_labels σ)
  obtain ⟨b, hb, _⟩ := ht.unique (path_labels τ)
  obtain ⟨z, hz⟩ := ht.connect hh ha hb
  obtain ⟨w, hw⟩ := ht.connect hh hb ha
  exact ⟨a, b, z, w, ht.periodic_saddle (area hh) hm hσ ha,
    ht.periodic_saddle (area hh) hn hτ hb, hz, hw⟩

/-- The derivative is that of the composed signed return, computed at
a genuine fixed point of this composition. -/
theorem PeriodicSaddle.actual_saddle {m : ℤ} (hs : PeriodicSaddle F σ m a)
    (ht : Tested F) :
    segment F (labels σ) (hitPeriod σ m) (a 0) = a 0 ∧
    DifferentiableAt ℝ (segment F (labels σ) (hitPeriod σ m)) (a 0) ∧
    Hyperbolic.Saddle (fderiv ℝ (segment F (labels σ) (hitPeriod σ m)) (a 0)) := by
  obtain ⟨hd, he⟩ := ht.segment_derivative (path_labels σ) hs.orbit (hitPeriod σ m)
  refine ⟨?_, hd, ?_⟩
  · rw [segment_orbit hs.orbit, hitPeriod_cast hs.positive]
    simpa only [zero_add] using hs.periodic 0
  · rw [he]
    exact hs.saddle

/-- The neighborhood of frequency pairs is independent of both words and periods. -/
theorem robust_connections (hr : ∀ i, Table.RawBounds i (raw i)) :
    ∀ᶠ h in 𝓝 Physical.frequencies,
      ∀ (σ τ : ℤ → Word) (m n : ℤ), 0 < m → 0 < n →
      Function.Periodic σ m → Function.Periodic τ n →
      ∃ (a b : ℤ → Plane) (z w : Transverse.Path),
        PeriodicSaddle (Nearby.returnMap h) σ m a ∧
        PeriodicSaddle (Nearby.returnMap h) τ n b ∧
        Connection (Nearby.returnMap h) σ τ a b z ∧
        Connection (Nearby.returnMap h) τ σ b a w := by
  filter_upwards [transfer hr] with h hh
  exact fun _ _ _ _ => hh.1.both_directions hh.2.2

/-- At the nominal pair the endpoints are the canonical orbits, including
the individual short and long cycles. -/
theorem nominal_connections (hr : AllRows) (σ τ : ℤ → Word) :
    ∃ z, Connection Physical.returnMap σ τ (hr.orbit σ) (hr.orbit τ) z :=
  (nominal hr.raw_bounds).connect (h := Physical.frequencies)
    positive_frequencies.self_of_nhds (hr.orbit_spec σ) (hr.orbit_spec τ)

theorem Tested.near_tube (ht : Tested (Nearby.returnMap h)) (hh : 0 < h 0)
    (hp : Itinerary.Path p) (hz : SectionOrbit (Nearby.returnMap h) p z) :
    ∀ᶠ y : Transverse.Path in 𝓝 z, ∀ n, (h, y n) ∈ tube (p n) := by
  obtain ⟨η, hη, hm⟩ := ht.interior
  obtain ⟨_, _, he⟩ := Slow.Continuation.localize (x := z) (p := h) (c := p)
    branch_smooth tube_open (closure_hits hh hη (hm hp hz))
  have ht' : Tendsto (fun y => (h,y)) (𝓝 z) (𝓝 (h,z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht'.eventually he] with y hy n
  exact (hy n).1

/-- A true first return of the flow on the specified energy surface,
including the absence of an earlier zero and the pair signs at the hit. -/
structure TrueHit (h : Nearby.Freq) (i : Node) (y y' : Plane) : Prop where
  box : Section.InBox i true y.1 y.2
  step : y' = Nearby.returnMap h i y
  energy : ∀ t, Modal.energy (1 / 2000) (Nearby.G ((h,y),t)) = 1001 / 2000
  positive : 0 < Nearby.time h y
  stop : Nearby.p ((h,y), Nearby.time h y) = 0
  negative : Nearby.x ((h,y), Nearby.time h y) < 0
  first : ∀ t ∈ Ioo 0 (Nearby.time h y), Nearby.p ((h,y),t) < 0
  flight : Nearby.G ((h,y), Nearby.time h y) =
    Modal.reflectPairs (Physical.signs i) (Physical.initial y')

theorem TrueHit.of_tube {i : Node} {y y' : Plane} (hy : (h,y) ∈ tube i)
    (he : y' = Nearby.returnMap h i y) :
    TrueHit h i y y' := by
  have hb := tube_box hy
  obtain ⟨ht, hp, hx, hf⟩ := Nearby.time_spec hy.1 hb
  exact ⟨hb, he, Nearby.energy h hb, ht, hp, hx, hf, he.symm ▸ Nearby.path_time hy.1 hb⟩

/-- Both curves of the section crossing follow the original first-return
flow on their respective half-lines. One parameter neighborhood works
for all hits. -/
theorem Connection.physical_crossing (hz : Connection (Nearby.returnMap h) σ τ a b z)
    (ht : Tested (Nearby.returnMap h)) (hh : 0 < h 0) :
    ∃ (s u : Plane) (q w : ℝ → Transverse.Path),
      Hyperbolic.wedge s u = 1 ∧ Transverse.Curve z 0 s q ∧ Transverse.Curve z 0 u w ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        (∀ n : ℤ, 0 ≤ n → TrueHit h (labels τ n) (q t n) (q t (n+1))) ∧
        (∀ n : ℤ, n < 0 → TrueHit h (labels σ n) (w t n) (w t (n+1))) ∧
        Tendsto (fun n => q t n - b n) atTop (𝓝 0) ∧
        Tendsto (fun n => w t n - a n) atBot (𝓝 0) := by
  obtain ⟨s, u, q, w, hw, hq, hw', he⟩ := hz.crossing
  have hu := ht.near_tube hh (path_splice σ τ) hz.orbit
  refine ⟨s, u, q, w, hw, hq, hw', ?_⟩
  filter_upwards [he, hq.near.eventually hu, hw'.near.eventually hu] with t hstep h₁ h₂
  refine ⟨fun n hn => TrueHit.of_tube ?_ (hstep.1 n hn),
    fun n hn => TrueHit.of_tube ?_ (hstep.2.1 n hn), hstep.2.2⟩
  · simpa only [splice, ite_eq_right (not_lt.mpr hn)] using h₁ n
  · simpa only [splice, ite_eq_left hn] using h₂ n

end Kirchhoff.Planar
