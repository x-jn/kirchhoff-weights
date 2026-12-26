module

public import Kirchhoff.Slow.CodedEstimate

@[expose] public section

/-!
# Joint bounds in the fast and slow inputs

A single compact set of frame coordinates and a finite table of smooth
branches suffice. We choose the width of a fast cutoff only after choosing
the slow rectangle. The derivative bounds hold independently of the
detuning, the itinerary, the block size and the number of hit coordinates.
-/

noncomputable section

namespace Kirchhoff.Slow.Increments

open Kirchhoff.Itinerary
open Filter Set Metric
open scoped Topology ContDiff

section Partial

variable {F X Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {B : F → X → Y} {u : F × X} {K : Set F} {r : ℝ}

private theorem partial_smooth {n : ℕ∞ω}
    (h : ContDiffAt ℝ (n + 1) (Function.uncurry B) u) :
    ContDiffAt ℝ n (Function.uncurry (fun p => fderiv ℝ (B p))) u := by
  let A : F × X → X → Y := fun v => B v.1
  have ha : ContDiffAt ℝ (n + 1) (Function.uncurry A) (u, u.2) :=
    h.comp (u, u.2) (f := fun z => (z.1.1, z.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ha.fderiv_succ (g := Prod.snd) contDiffAt_snd

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem derivative_support
    (ho : ∀ p ∈ K, ∀ x, r < ‖x‖ → B p x = 0) :
    ∀ p ∈ K, ∀ x, r < ‖x‖ → fderiv ℝ (B p) x = 0 := by
  intro p hp x hx
  have he : B p =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds hx)] with y hy
    exact ho p hp y hy
  rw [he.fderiv_eq, fderiv_const_apply]

omit [NormedSpace ℝ F] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem compact_values [ProperSpace X] (hk : IsCompact K)
    (hc : ∀ p ∈ K, ∀ x, ContinuousAt (Function.uncurry B) (p, x))
    (ho : ∀ p ∈ K, ∀ x, r < ‖x‖ → B p x = 0) :
    ∃ L ≥ 0, ∀ p ∈ K, ∀ x, ‖B p x‖ ≤ L := by
  have h := hk.prod (isCompact_closedBall (0 : X) r)
  obtain ⟨C, hC⟩ := h.exists_bound_of_continuousOn (f := Function.uncurry B)
    (fun u hu => (hc u.1 hu.1 u.2).continuousWithinAt)
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro p hp x
  rcases le_or_gt ‖x‖ r with hx | hx
  · exact (hC (p, x) ⟨hp, by simpa [mem_closedBall] using hx⟩).trans (le_max_right _ _)
  · rw [ho p hp x hx, norm_zero]
    exact le_max_left _ _

/-- Compactness in parameters and support in the active variables give
a single constant controlling the first two partial derivatives. -/
theorem uniform_input_bounds [ProperSpace X] (hk : IsCompact K)
    (hc : ∀ p ∈ K, ∀ x, ContDiffAt ℝ 2 (Function.uncurry B) (p, x))
    (ho : ∀ p ∈ K, ∀ x, r < ‖x‖ → B p x = 0) :
    ∃ L ≥ 0, ∀ p ∈ K, ContDiff ℝ 2 (B p) ∧ Discretize.Bounds (B p) L L := by
  have h₁ : ∀ p ∈ K, ∀ x, ContDiffAt ℝ 1
      (Function.uncurry (fun p => fderiv ℝ (B p))) (p, x) :=
    fun p hp x => partial_smooth (n := 1) (hc p hp x)
  have h₂ : ∀ p ∈ K, ∀ x, ContDiffAt ℝ 0
      (Function.uncurry (fun p => fderiv ℝ (fderiv ℝ (B p)))) (p, x) :=
    fun p hp x => partial_smooth (n := 0) (h₁ p hp x)
  obtain ⟨D, hD, hd⟩ := compact_values hk (fun p hp x => (h₁ p hp x).continuousAt)
    (derivative_support ho)
  obtain ⟨H, _, hh⟩ := compact_values hk (fun p hp x => (h₂ p hp x).continuousAt)
    (derivative_support (derivative_support ho))
  refine ⟨max D H, hD.trans (le_max_left _ _), ?_⟩
  intro p hp
  have hdiff : ContDiff ℝ 2 (B p) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (hc p hp x).comp x (f := fun y => (p, y)) (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨hdiff, (Discretize.bounds_of_C2 hdiff (hd p hp) (hh p hp)).weaken
    (le_max_left _ _) (le_max_right _ _)⟩

end Partial

variable {c f : ContDiffBump (0 : ℝ)} {T : HitTable}
  {R r : ℝ} {p : Parameter} {i : Node} {x : Point × SlowPair}

/-- Outside the product of the two cutoff rectangles the increment is zero. -/
theorem pairStep_outer_fast (hx : f.rOut < ‖x.1‖) : pairStep c f T i p x = 0 := by
  rw [Prod.norm_def, lt_max_iff] at hx
  rcases hx with h | h
  · rw [pairStep, f.zero_of_le_dist (x := x.1.1) (by simpa using h.le), zero_mul, zero_smul]
  · rw [pairStep, f.zero_of_le_dist (x := x.1.2) (by simpa using h.le), mul_zero, zero_smul]

theorem pairStep_outer (hx : max f.rOut c.rOut < ‖x‖) : pairStep c f T i p x = 0 := by
  rw [Prod.norm_def, lt_max_iff] at hx
  rcases hx with h | h
  · exact pairStep_outer_fast ((le_max_left _ _).trans_lt h)
  · rw [pairStep, cutTable, clip_outer _ _ _ ((le_max_right _ _).trans h.le), smul_zero]

theorem pairStep_smooth
    (hd : ‖x.1‖ ≤ f.rOut → ‖x.2‖ ≤ c.rOut →
      ContDiffAt ℝ 2 (Function.uncurry (T i)) ((p.1, p.2 + x.1), unphase x.2)) :
    ContDiffAt ℝ 2 (Function.uncurry (pairStep c f T i)) (p, x) := by
  rcases le_or_gt ‖x.1‖ f.rOut with h | h
  · let H := fun z : Parameter => translated (T i z)
    have h₀ : ContDiffAt ℝ 2 (Function.uncurry (clip c H)) ((p.1, p.2 + x.1), x.2) := by
      apply clip_local
      intro hy
      have hu : ContDiff ℝ 2 unphase := reflectVelocity.contDiff.add contDiff_const
      let u : Parameter × SlowPair := ((p.1, p.2 + x.1), x.2)
      have hB := (hd h hy).comp u (f := fun y => (y.1, unphase y.2))
        (contDiffAt_fst.prodMk (hu.contDiffAt.comp u contDiffAt_snd))
      exact reflectVelocity.contDiff.contDiffAt.comp u hB
    let A := fun y : Parameter × (Point × SlowPair) => ((y.1.1, y.1.2 + y.2.1), y.2.2)
    have hA : ContDiff ℝ 2 A := by unfold A; fun_prop
    have hf : ContDiff ℝ 2 f := f.contDiff (n := 2)
    exact ((hf.contDiffAt.comp (p,x) contDiffAt_snd.fst.fst).mul
      (hf.contDiffAt.comp (p,x) contDiffAt_snd.fst.snd)).smul (h₀.comp (p,x) (f := A) hA.contDiffAt)
  · apply (contDiffAt_const (c := (0 : SlowPair))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_snd.fst.norm).eventually (lt_mem_nhds h)] with y hy
    exact pairStep_outer_fast hy

/-- Simultaneously thicken the detuning parameter and the planar input.
This argument uses only smoothness on the original closed frame boxes at
zero detuning. -/
theorem thick_tube
    (hd : ∀ i, ∀ a : Point, ‖a‖ ≤ R → ∀ y, ‖y‖ ≤ c.rOut →
      ContDiffAt ℝ 2 (Function.uncurry (T i)) ((0, a), unphase y)) :
    ∃ r > 0, ∀ i, ∀ p ∈ box r R, ∀ z : Point, ‖z‖ ≤ r → ∀ y, ‖y‖ ≤ c.rOut →
      ContDiffAt ℝ 2 (Function.uncurry (T i)) ((p.1, p.2 + z), unphase y) := by
  let K := closedBall (0 : Point) R ×ˢ closedBall (0 : SlowPair) c.rOut
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let A := fun q : Parameter × (Point × SlowPair) =>
    ((q.1.1, q.2.1 + q.1.2), unphase q.2.2)
  have hu : ∀ᶠ e : Parameter in 𝓝 0, ∀ i, ∀ y ∈ K,
      ContDiffAt ℝ 2 (Function.uncurry (T i)) (A (e, y)) := by
    refine eventually_all.mpr fun i => hK.eventually_forall_of_forall_eventually ?_
    intro y hy
    have hi : ContDiffAt ℝ 2 (Function.uncurry (T i)) (A (0, y)) := by
      simpa only [A, Prod.fst_zero, Prod.snd_zero, add_zero] using
        hd i y.1 (by simpa [mem_closedBall] using hy.1)
          y.2 (by simpa [mem_closedBall] using hy.2)
    have hA : Continuous A := by unfold A unphase; fun_prop
    exact (hA.continuousAt (x := (0, y))).eventually (hi.eventually (by norm_num))
  obtain ⟨r, hr, hh⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hu
  refine ⟨r, hr, ?_⟩
  intro i p hp z hz y hy
  have hmem : (p.1, z) ∈ closedBall (0 : Parameter) r := by
    rw [mem_closedBall, dist_zero_right]
    exact norm_prod_le_iff.mpr ⟨by simpa [mem_closedBall] using hp.1, hz⟩
  exact hh hmem i (p.2, y) ⟨hp.2, by simpa [mem_closedBall] using hy⟩


private theorem bounds_translate {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {D H : ℝ}
    (hb : Discretize.Bounds F D H) (a : X) :
    Discretize.Bounds (fun x => F (x + a)) D H := by
  refine ⟨fun x => (differentiableAt_comp_add_right a).mpr (hb.diff _), ?_, ?_⟩
  · intro x
    rw [fderiv_comp_add_right]
    exact hb.first _
  · intro x y
    rw [fderiv_comp_add_right, fderiv_comp_add_right]
    simpa only [add_sub_add_right_eq_sub] using hb.variation (x + a) (y + a)

/-- The uniform C² and first variation bounds on the actual centered
increments hold for every coding and every choice of frame origins. -/
theorem centeredStep_bounds
    (hd : ∀ i, ∀ a : Point, ‖a‖ ≤ f.rOut → ∀ y : SlowPair, ‖y‖ ≤ c.rOut →
      ContDiffAt ℝ 2 (Function.uncurry (T i)) ((0, a), unphase y)) :
    ∃ L ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝 0, ∀ σ a i,
      ContDiff ℝ 2 (centeredStep c f T σ a ε i) ∧
      Discretize.Bounds (centeredStep c f T σ a ε i) L L := by
  obtain ⟨r, hr, ht⟩ := thick_tube hd
  have hk : IsCompact (box r 0) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hstep : ∀ i, ∀ p ∈ box r 0, ∀ x,
      ContDiffAt ℝ 2 (Function.uncurry (pairStep c f T i)) (p, x) := by
    rintro i ⟨ε, u⟩ hp x
    obtain ⟨he, hu⟩ := mem_box.mp hp
    obtain rfl := norm_le_zero_iff.mp hu
    apply pairStep_smooth
    intro hx hy
    simpa only [zero_add, add_zero] using
      ht i (ε, x.1) (mem_box.mpr ⟨he, hx⟩) 0 (by simpa using hr.le) x.2 hy
  choose L hL using fun i => uniform_input_bounds hk (hstep i)
    (r := max f.rOut c.rOut) (fun _ _ _ hx => pairStep_outer hx)
  obtain ⟨M, hM⟩ := (Set.finite_range L).bddAbove
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hr] with ε he
  intro σ a i
  have hm := (hM (Set.mem_range_self (labels σ i))).trans (le_max_right 0 M)
  have hε : (ε, (0 : Point)) ∈ box r 0 := ⟨he, by simp⟩
  obtain ⟨h₁, h₂⟩ := (hL (labels σ i)).2 (ε, 0) hε
  have heq : centeredStep c f T σ a ε i =
      fun z => pairStep c f T (labels σ i) (ε, 0) (z + (a i, 0)) := by
    funext z
    change _ = pairStep c f T (labels σ i) (ε, 0) (z.1 + a i, z.2 + 0)
    rw [add_zero]
    rfl
  rw [heq]
  exact ⟨h₁.comp (contDiff_id.add contDiff_const), bounds_translate (h₂.weaken hm hm) _⟩

end Kirchhoff.Slow.Increments
