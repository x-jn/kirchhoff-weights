module

public import Kirchhoff.Dynamics.PlanarArcs

@[expose] public section

/-!
# Smooth continuation of the full planar itinerary

Work with the physical section coordinates of every hit at once. The
strict box margin allows the local implicit equation to be posed on
an open neighborhood in the space of bounded sequences. Uniqueness
in the rectangles then identifies its solution with the selected
trajectory, for arbitrary admissible paths including splices.
-/

noncomputable section

open Filter Topology BoundedContinuousFunction
open scoped ContDiff

namespace Kirchhoff.Planar

open Certificate Certificate.Symbolic Itinerary

variable {h : Nearby.Freq} {p : ℤ → Node} {a : ℤ → Plane}

/-- The unique bounded section trajectory on the prescribed rectangles.
Outside the tested domain or for an inadmissible code we use zero. -/
def orbit (p : ℤ → Node) (h : Nearby.Freq) : ℤ →ᵇ Plane := by
  classical
  exact if hc : Itinerary.Path p ∧ Tested (Nearby.returnMap h) then
    sectionPath (hc.2.unique hc.1).choose_spec.1
  else 0

theorem orbit_spec (hp : Itinerary.Path p) (ht : Tested (Nearby.returnMap h)) :
    SectionOrbit (Nearby.returnMap h) p (orbit p h) := by
  have hc := And.intro hp ht
  rw [orbit, dite_eq_left hc]
  exact (ht.unique hp).choose_spec.1

theorem orbit_eq (hp : Itinerary.Path p) (ht : Tested (Nearby.returnMap h))
    (ha : SectionOrbit (Nearby.returnMap h) p a) : (orbit p h : ℤ → Plane) = a :=
  (ht.unique hp).unique (orbit_spec hp ht) ha

set_option maxRecDepth 4096 in
/-- Continue a single orbit as a smooth map into the sup norm space.
A single frequency neighborhood works simultaneously for every hit. -/
theorem Tested.continue_orbit (ht : Tested (Nearby.returnMap h)) (hh : 0 < h 0)
    (hp : Itinerary.Path p) (ha : SectionOrbit (Nearby.returnMap h) p a) :
    ∃ f : Nearby.Freq → (ℤ →ᵇ Plane), ContDiffAt ℝ ∞ f h ∧ f h = sectionPath ha ∧
      ∀ᶠ k in 𝓝 h, SectionOrbit (Nearby.returnMap k) p (f k) := by
  obtain ⟨η, hη, hm⟩ := ht.interior
  obtain ⟨N, hN, hloc⟩ := Slow.Continuation.localize
    (x := sectionPath ha) (p := h) (c := p)
    branch_smooth tube_open (closure_hits hh hη (hm hp ha))
  have he (n : ℤ) : sectionPath ha (n+1) = N (p n) (h, sectionPath ha n) :=
    (ha.2 n).trans (hloc.self_of_nhds n).2.self_of_nhds
  have hd (n : ℤ) (v : Plane) :
      fderiv ℝ (N (p n)) (h, sectionPath ha n) (0,v) =
        fderiv ℝ (Nearby.returnMap h (p n)) (a n) v := by
    rw [← (hloc.self_of_nhds n).2.fderiv_eq]
    exact branch_phase (hloc.self_of_nhds n).1 v
  obtain ⟨f, hf, h0, hs, _⟩ := Slow.Continuation.continue_orbit hN he hd (ht.unweighted hp ha)
  have htend : Tendsto (fun k => (k,f k)) (𝓝 h) (𝓝 (h, sectionPath ha)) := by
    rw [← h0]
    exact tendsto_id.prodMk_nhds hf.continuousAt
  refine ⟨f, hf, h0, ?_⟩
  filter_upwards [htend.eventually hloc, hs] with k hk hrec
  constructor
  · intro n
    have hbox : (k, f k n) ∈ tube (p n) := (hk n).1
    exact le_of_lt hbox.2
  · intro n
    exact (hrec n).trans (hk n).2.self_of_nhds.symm

theorem orbit_smooth (hp : Itinerary.Path p) (hh : 0 < h 0)
    (hT : ∀ᶠ k in 𝓝 h, Tested (Nearby.returnMap k)) :
    ContDiffAt ℝ ∞ (orbit p) h := by
  have ht := hT.self_of_nhds
  obtain ⟨f, hf, _, hs⟩ := ht.continue_orbit hh hp (orbit_spec hp ht)
  apply hf.congr_of_eventuallyEq
  filter_upwards [hT, hs] with k hk ha
  exact BoundedContinuousFunction.ext (congrFun (orbit_eq hp hk ha))

theorem orbit_hit_smooth (hp : Itinerary.Path p) (hh : 0 < h 0)
    (hT : ∀ᶠ k in 𝓝 h, Tested (Nearby.returnMap k)) (n : ℤ) :
    ContDiffAt ℝ ∞ (fun k => orbit p k n) h :=
  (evalCLM ℝ (β := Plane) n).contDiff.comp_contDiffAt h (orbit_smooth hp hh hT)

theorem orbit_smooth_near (hr : ∀ i, Table.RawBounds i (raw i)) :
    ∀ᶠ h in 𝓝 Physical.frequencies, ∀ {p : ℤ → Node},
      Itinerary.Path p → ContDiffAt ℝ ∞ (orbit p) h := by
  filter_upwards [(transfer hr).eventually_nhds] with h ht p hp
  exact orbit_smooth hp (ht.self_of_nhds.2.2 0) (ht.mono fun _ hh => hh.1)

/-- Positivity of the base frequency and strict tests at a single parameter
already suffice for smooth dependence in the norm of bounded sequences. -/
theorem Tested.orbit_smooth (ht : Tested (Nearby.returnMap h)) (hh : 0 < h 0)
    (hp : Itinerary.Path p) : ContDiffAt ℝ ∞ (orbit p) h :=
  Planar.orbit_smooth hp hh (ht.eventually hh)

theorem Tested.orbit_hit_smooth (ht : Tested (Nearby.returnMap h)) (hh : 0 < h 0)
    (hp : Itinerary.Path p) (n : ℤ) :
    ContDiffAt ℝ ∞ (fun k => orbit p k n) h :=
  Planar.orbit_hit_smooth hp hh (ht.eventually hh) n

private theorem branch_total {i : Node} {z : Plane}
    (hh : 0 < h 0) (hz : Section.InBox i true z.1 z.2) (u : Nearby.Freq) (v : Plane) :
    fderiv ℝ (branch i) (h,z) (u,v) =
      fderiv ℝ (Nearby.returnMap h i) z v +
      fderiv ℝ (fun k => Nearby.returnMap k i z) h u := by
  have hd : HasFDerivAt (branch i) (fderiv ℝ (branch i) (h,z)) (h,z) :=
    ((Nearby.returnMap_smooth hh hz).differentiableAt (by simp)).hasFDerivAt
  have h₁ : fderiv ℝ (Nearby.returnMap h i) z = _ :=
    (hd.comp z (hasFDerivAt_prodMk_right h z)).fderiv
  have h₂ : fderiv ℝ (fun k => Nearby.returnMap k i z) h = _ :=
    (hd.comp h (hasFDerivAt_prodMk_left h z)).fderiv
  rw [h₁, h₂, show (u,v) = ((0,v) + (u,0) : Nearby.Freq × Plane) by simp, map_add]
  rfl

/-- Differentiate the actual signed section return. The perturbation of
the incoming point and the perturbation of the frequencies are separate
terms in the same physical coordinates. -/
theorem Tested.orbit_variation (ht : Tested (Nearby.returnMap h)) (hh : 0 < h 0)
    (hp : Itinerary.Path p) (u : Nearby.Freq) (n : ℤ) :
    fderiv ℝ (orbit p) h u (n+1) =
      fderiv ℝ (Nearby.returnMap h (p n)) (orbit p h n) (fderiv ℝ (orbit p) h u n) +
      fderiv ℝ (fun k => Nearby.returnMap k (p n) (orbit p h n)) h u := by
  have hd := ((ht.orbit_smooth hh hp).differentiableAt (by simp)).hasFDerivAt
  have he (m : ℤ) := (evalCLM ℝ (β := Plane) m).hasFDerivAt.comp h hd
  have hi := (orbit_spec hp ht).inBox n
  have hf : DifferentiableAt ℝ (branch (p n)) (h, orbit p h n) :=
    (Nearby.returnMap_smooth hh hi).differentiableAt (by simp)
  have hrec : (fun k => orbit p k (n+1)) =ᶠ[𝓝 h]
      (fun k => branch (p n) (k, orbit p k n)) :=
    (ht.eventually hh).mono fun _ hk => (orbit_spec hp hk).2 n
  have hl := hf.hasFDerivAt.comp h ((hasFDerivAt_id h).prodMk (he n))
  have hL := congrArg (fun L : Nearby.Freq →L[ℝ] Plane => L u)
    ((he (n+1)).unique (hl.congr_of_eventuallyEq hrec))
  exact hL.trans (branch_total hh hi u (fderiv ℝ (orbit p) h u n))

/-- A common bound on the frequency derivatives on the compact boxes
controls the derivative of the entire orbit uniformly over all codes. -/
theorem Tested.orbit_variation_bound (ht : Tested (Nearby.returnMap h)) (hh : 0 < h 0)
    (hp : Itinerary.Path p) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ (i : Node) (z : Plane),
      ‖coords i z‖ ≤ Section.radius → ‖fderiv ℝ (fun k => Nearby.returnMap k i z) h‖ ≤ C) :
    ‖fderiv ℝ (orbit p) h‖ ≤ 2224 * C := by
  have ha := orbit_spec hp ht
  have hinv := ht.inverse_2224 hp ha (r := 0) le_rfl (by norm_num) 0
  simp only [Bilateral.weight_zero] at hinv
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let x := fderiv ℝ (orbit p) h u
  let y (n : ℤ) := fderiv ℝ (fun k => Nearby.returnMap k (p (n-1))
    (orbit p h (n-1))) h u
  have hy (n : ℤ) : 1 * ‖y n‖ ≤ C * ‖u‖ := by
    rw [one_mul]
    exact (ContinuousLinearMap.le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right (hb _ _ (ha.1 (n-1))) (norm_nonneg _))
  obtain ⟨z, _, hz, hu⟩ := hinv.solve y _ hy
  have he : (x : ℤ → Plane) = z :=
    hu x (fun n => by simpa only [y, x, add_sub_cancel_right] using
      ht.orbit_variation hh hp u n)
      ⟨‖x‖, fun n => by rw [one_mul]; exact x.norm_coe_le_norm n⟩
  rw [mul_assoc]
  apply norm_le_of_nonempty.mpr
  intro n
  change ‖x n‖ ≤ _
  rw [congrFun he n]
  simpa only [one_mul] using hz n

theorem frequency_derivative_smooth {i : Node} {z : Plane} (hh : 0 < h 0)
    (hz : Section.InBox i true z.1 z.2) :
    ContDiffAt ℝ ∞ (fun w : Nearby.Freq × Plane =>
      fderiv ℝ (fun k => Nearby.returnMap k i w.2) w.1) (h,z) := by
  refine ContDiffAt.fderiv (n := ∞)
    (f := fun w : Nearby.Freq × Plane => fun k => Nearby.returnMap k i w.2)
    (g := Prod.fst) ?_ contDiffAt_fst (by simp)
  exact (Nearby.returnMap_smooth hh hz).comp
    (f := fun u : (Nearby.Freq × Plane) × Nearby.Freq => (u.2, u.1.2))
    ((h,z),h) (contDiffAt_snd.prodMk contDiffAt_fst.snd)

/-- On compact sets of allowed frequencies, the derivative bound can be
chosen before the itinerary, including for nonperiodic connections. -/
theorem uniform_orbit_variation {K : Set Nearby.Freq} (hK : IsCompact K)
    (hpos : ∀ k ∈ K, 0 < k 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ K, Tested (Nearby.returnMap h) →
      ∀ {p : ℤ → Node}, Itinerary.Path p → ‖fderiv ℝ (orbit p) h‖ ≤ C := by
  let J (i : Node) := chart i '' Metric.closedBall (0 : Plane) Section.radius
  have hc (i : Node) : IsCompact (K ×ˢ J i) :=
    hK.prod ((isCompact_closedBall _ _).image (chart_smooth i).continuous)
  let D (i : Node) (w : Nearby.Freq × Plane) :=
    fderiv ℝ (fun k => Nearby.returnMap k i w.2) w.1
  have hd (i : Node) : ContinuousOn (D i) (K ×ˢ J i) := by
    rintro ⟨k,z⟩ ⟨hk, ⟨u, hu, rfl⟩⟩
    have hz := chart_inBox (i := i) (z := u) (by simpa using hu)
    exact (frequency_derivative_smooth (hpos k hk) hz).continuousAt.continuousWithinAt
  choose B hB using fun i => (hc i).exists_bound_of_continuousOn (hd i)
  obtain ⟨R, hR⟩ := (Set.finite_range B).bddAbove
  refine ⟨2224 * max 1 R, by positivity, ?_⟩
  intro k hk ht p hp
  apply ht.orbit_variation_bound (hpos _ hk) hp (by positivity)
  intro i z hz
  have hm : z ∈ J i := ⟨coords i z, by simpa using hz, chart_coords _ _⟩
  exact (hB i (k,z) ⟨hk, hm⟩).trans ((hR (Set.mem_range_self _)).trans (le_max_right ..))

/-- Independent frequency intervals supporting the entire planar code
space. One common bound controls the first derivative into the space of
bounded section trajectories. -/
theorem compact_continuation (hr : ∀ i, Table.RawBounds i (raw i)) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ h : Nearby.Freq,
      (∀ i, |h i - Physical.frequencies i| ≤ r) →
      (∀ i, 0 < h i) ∧ Tested (Nearby.returnMap h) ∧ ConservesArea (Nearby.returnMap h) ∧
        ∀ {p : ℤ → Node}, Itinerary.Path p →
          SectionOrbit (Nearby.returnMap h) p (orbit p h) ∧
          ContDiffAt ℝ ∞ (orbit p) h ∧ ‖fderiv ℝ (orbit p) h‖ ≤ C := by
  obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff_ball.mp (transfer hr)
  have hr₂ := half_pos hs
  let K := Metric.closedBall Physical.frequencies (s / 2)
  have hsub : K ⊆ Metric.ball Physical.frequencies s :=
    Metric.closedBall_subset_ball (half_lt_self hs)
  obtain ⟨C, hC, hb⟩ := uniform_orbit_variation (K := K) (isCompact_closedBall _ _)
    (fun k hk => (he k (hsub hk)).2.2 0)
  refine ⟨_, C, hr₂, hC, ?_⟩
  intro k hk
  have hm : k ∈ K := by
    apply (dist_pi_le_iff hr₂.le).2
    simpa only [Real.dist_eq] using hk
  obtain ⟨ht, ha, hp⟩ := he k (hsub hm)
  exact ⟨hp, ht, ha, fun hc => ⟨orbit_spec hc ht, ht.orbit_smooth (hp 0) hc, hb k hm ht hc⟩⟩

end Kirchhoff.Planar
