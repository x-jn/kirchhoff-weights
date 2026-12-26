module

public import Kirchhoff.Slow.Increments
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Uniform first-order bounds for an elementary return

Work on the real lift of the angle. The slow block argument uses a compact
neighborhood of its limiting orbit. A scalar cutoff on a larger rectangle
lets us use globally bounded increments on this lift, with exactly the
original values and derivatives near the chosen orbit.

For the parameter we keep the detuning and the two frame coordinates
together. The increments are differentiated in their slow input. The same
mean value estimate controls changes in the increments and in their
derivatives due to a change of parameter.
-/

noncomputable section

namespace Kirchhoff.Slow.Increments

open Set Metric Filter
open scoped Topology ContDiff

abbrev SlowPair := ℝ × ℝ

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A cutoff for the *increment*, leaving the identity part of the map unchanged. -/
def clip (c : ContDiffBump (0 : ℝ)) (B : F → SlowPair → G) (p : F) (x : SlowPair) :=
  (c x.1 * c x.2) • B p x

variable {c : ContDiffBump (0 : ℝ)} {B : F → SlowPair → G} {p : F} {x : SlowPair}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem clip_inner (c : ContDiffBump (0 : ℝ)) (B : F → SlowPair → G) (p : F)
    {x : SlowPair} (hx : ‖x‖ ≤ c.rIn) : clip c B p x = B p x := by
  rw [Prod.norm_def, max_le_iff] at hx
  rw [clip, c.one_of_mem_closedBall (by simpa [mem_closedBall] using hx.1),
    c.one_of_mem_closedBall (by simpa [mem_closedBall] using hx.2), one_mul, one_smul]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem clip_inner_eq (B : F → SlowPair → G) (p : F)
    (hx : ‖x‖ < c.rIn) : clip c B p =ᶠ[𝓝 x] B p := by
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx)] with y hy
  exact clip_inner c B p (le_of_lt hy)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem clip_outer (c : ContDiffBump (0 : ℝ)) (B : F → SlowPair → G) (p : F)
    {x : SlowPair} (hx : c.rOut ≤ ‖x‖) : clip c B p x = 0 := by
  rw [Prod.norm_def, le_max_iff] at hx
  rcases hx with h | h
  · rw [clip, c.zero_of_le_dist (by simpa using h), zero_mul, zero_smul]
  · rw [clip, c.zero_of_le_dist (x := x.2) (by simpa using h), mul_zero, zero_smul]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem clip_outer_eq (B : F → SlowPair → G) (p : F)
    (hx : c.rOut < ‖x‖) : clip c B p =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds hx)] with y hy
  exact clip_outer c B p (le_of_lt hy)

/-- Value and slow derivative in the product norm. -/
def jet (B : F → SlowPair → G) (u : F × SlowPair) :=
  (B u.1 u.2, fderiv ℝ (B u.1) u.2)

theorem jet_smooth {u : F × SlowPair}
    (h : ContDiffAt ℝ 2 (Function.uncurry B) u) :
    ContDiffAt ℝ 1 (jet B) u := by
  let A : F × SlowPair → SlowPair → G := fun v => B v.1
  have hA : ContDiffAt ℝ 2 (Function.uncurry A) (u, u.2) :=
    h.comp (u, u.2) (f := fun w => (w.1.1, w.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (h.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).prodMk
    (hA.fderiv (g := Prod.snd) contDiffAt_snd (by norm_num))

theorem clip_smooth {u : F × SlowPair}
    (h : ContDiffAt ℝ 2 (Function.uncurry B) u) :
    ContDiffAt ℝ 2 (Function.uncurry (clip c B)) u := by
  have hb : ContDiff ℝ 2 c := c.contDiff (n := 2)
  exact ((hb.contDiffAt.comp u contDiffAt_snd.fst).mul
    (hb.contDiffAt.comp u contDiffAt_snd.snd)).smul h

theorem clip_local (c : ContDiffBump (0 : ℝ)) (B : F → SlowPair → G) (p : F) (x : SlowPair)
    (h : ‖x‖ ≤ c.rOut → ContDiffAt ℝ 2 (Function.uncurry B) (p, x)) :
    ContDiffAt ℝ 2 (Function.uncurry (clip c B)) (p, x) := by
  rcases le_or_gt ‖x‖ c.rOut with hx | hx
  · exact clip_smooth (h hx)
  · apply (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.norm.eventually (lt_mem_nhds hx)] with y hy
    exact clip_outer c B y.1 hy.le

omit [NormedSpace ℝ F] in
theorem jet_clip_outer {u : F × SlowPair} (hx : c.rOut < ‖u.2‖) :
    jet (clip c B) =ᶠ[𝓝 u] (fun _ => 0) := by
  filter_upwards [continuousAt_snd.norm.eventually (lt_mem_nhds hx)] with y hy
  have h : c.rOut < ‖y.2‖ := hy
  have he := clip_outer_eq B y.1 h
  rw [jet, he.eq_of_nhds, he.fderiv_eq, fderiv_const_apply]
  rfl

/-- The parameter may vary on a compact convex set. -/
structure Regular (B : F → SlowPair → G) (K : Set F) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  diff : ∀ p ∈ K, Differentiable ℝ (B p)
  bounded : ∀ p ∈ K, ∀ x, ‖jet B (p, x)‖ ≤ L
  lip : ∀ p ∈ K, ∀ q ∈ K, ∀ x y, ‖jet B (p, x) - jet B (q, y)‖ ≤ L * ‖(p, x) - (q, y)‖

private theorem compact_bounds {K : Set F} (hK : IsCompact K) {r : ℝ}
    {J : F × SlowPair → G}
    (hs : ∀ u ∈ K ×ˢ (Set.univ : Set SlowPair), ContDiffAt ℝ 1 J u)
    (hout : ∀ u : F × SlowPair, r < ‖u.2‖ → J =ᶠ[𝓝 u] (fun _ => 0)) :
    ∃ L, 0 ≤ L ∧ ∀ u ∈ K ×ˢ (Set.univ : Set SlowPair), ‖J u‖ ≤ L ∧ ‖fderiv ℝ J u‖ ≤ L := by
  have hcompact := hK.prod (isCompact_closedBall (0 : SlowPair) r)
  obtain ⟨C₀, hc₀⟩ := hcompact.exists_bound_of_continuousOn (f := J)
    (fun u hu => (hs u ⟨hu.1, trivial⟩).continuousAt.continuousWithinAt)
  obtain ⟨C₁, hc₁⟩ := hcompact.exists_bound_of_continuousOn (f := fderiv ℝ J)
    (fun u hu => ((hs u ⟨hu.1, trivial⟩).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  let L := max 0 (max C₀ C₁)
  have h₀ : 0 ≤ L := le_max_left _ _
  have h₁ : C₀ ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : C₁ ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  have hbound : ∀ u ∈ K ×ˢ (Set.univ : Set SlowPair), ‖J u‖ ≤ L ∧ ‖fderiv ℝ J u‖ ≤ L := by
    intro u hu
    rcases le_or_gt ‖u.2‖ r with hx | hx
    · have hmem : u ∈ K ×ˢ closedBall (0 : SlowPair) r :=
        ⟨hu.1, by simpa [mem_closedBall] using hx⟩
      exact ⟨(hc₀ u hmem).trans h₁, (hc₁ u hmem).trans h₂⟩
    · have he : J =ᶠ[𝓝 u] (fun _ => 0) := hout u hx
      rw [he.eq_of_nhds, he.fderiv_eq, fderiv_const_apply, norm_zero, norm_zero]
      exact ⟨h₀, h₀⟩
  exact ⟨L, h₀, hbound⟩

theorem clip_uniform {K : Set F} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hd : ∀ p ∈ K, ∀ x, ‖x‖ ≤ c.rOut → ContDiffAt ℝ 2 (Function.uncurry B) (p, x)) :
    ∃ L, Regular (clip c B) K L := by
  let J := jet (clip c B)
  have hs : ∀ u ∈ K ×ˢ (Set.univ : Set SlowPair), ContDiffAt ℝ 1 J u :=
    fun u hu => jet_smooth (clip_local c B u.1 u.2 (hd u.1 hu.1 u.2))
  obtain ⟨L, h₀, hbound⟩ := compact_bounds hK (r := c.rOut) hs (fun u hu => jet_clip_outer hu)
  refine ⟨L, h₀, ?_, fun p hp x => (hbound (p,x) ⟨hp, trivial⟩).1, ?_⟩
  · intro p hp x
    have hf := clip_local c B p x (hd p hp x)
    exact (hf.comp x (f := fun y => (p,y)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)
  · intro p hp q hq x y
    exact (hconv.prod convex_univ).norm_image_sub_le_of_norm_fderiv_le (f := J)
      (fun u hu => (hs u hu).differentiableAt one_ne_zero)
      (fun u hu => (hbound u hu).2) (show (q, y) ∈ K ×ˢ Set.univ from ⟨hq, trivial⟩)
      (show (p, x) ∈ K ×ˢ Set.univ from ⟨hp, trivial⟩)

namespace Regular

variable {L L' : ℝ} {K : Set F} {q : F}

omit [NormedSpace ℝ F] in
theorem mono (h : Regular B K L) (hL : L ≤ L') : Regular B K L' where
  nonneg := h.nonneg.trans hL
  diff := h.diff
  bounded p hp x := (h.bounded p hp x).trans hL
  lip p hp q hq x y := (h.lip p hp q hq x y).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

omit [NormedSpace ℝ F] in
theorem bounds (h : Regular B K L) (hp : p ∈ K) (x : SlowPair) :
    ‖B p x‖ ≤ L ∧ ‖fderiv ℝ (B p) x‖ ≤ L := norm_prod_le_iff.mp (h.bounded p hp x)

omit [NormedSpace ℝ F] in
theorem compare (h : Regular B K L) (hp : p ∈ K) (hq : q ∈ K) (x : SlowPair) :
    ‖B p x - B q x‖ ≤ L * ‖p - q‖ ∧
    ‖fderiv ℝ (B p) x - fderiv ℝ (B q) x‖ ≤ L * ‖p - q‖ := by
  have he : ‖(p, x) - (q, x)‖ = ‖p - q‖ := by
    simp [Prod.norm_def]
  have hi := h.lip p hp q hq x x
  rw [he] at hi
  exact norm_prod_le_iff.mp hi

omit [NormedSpace ℝ F] in
theorem deriv_lip (h : Regular B K L) (hp : p ∈ K) (x y : SlowPair) :
    ‖fderiv ℝ (B p) x - fderiv ℝ (B p) y‖ ≤ L * ‖x - y‖ := by
  have he : ‖(p, x) - (p, y)‖ = ‖x - y‖ := by
    simp [Prod.norm_def]
  have hi := h.lip p hp p hp x y
  rw [he] at hi
  exact (norm_prod_le_iff.mp hi).2

omit [NormedSpace ℝ F] in
theorem hits {T : ℕ → F → SlowPair → SlowPair} {u : ℕ → F} {N : ℕ}
    (h : ∀ j < N, Regular (T j) K L) (hu : ∀ j < N, u j ∈ K) :
    ArcBounds (fun j => T j (u j)) N L where
  value j hj x := ((h j hj).bounds (hu j hj) x).1
  diff j hj := (h j hj).diff _ (hu j hj)
  deriv j hj x := ((h j hj).bounds (hu j hj) x).2
  deriv_lip j hj := (h j hj).deriv_lip (hu j hj)

end Regular

/-- The detuning and the coordinates of one hit in its input frame. -/
abbrev Parameter := ℝ × SlowPair

def box (r R : ℝ) : Set Parameter := closedBall 0 r ×ˢ closedBall 0 R

theorem mem_box {r R ε : ℝ} {a : SlowPair} :
    (ε, a) ∈ box r R ↔ |ε| ≤ r ∧ ‖a‖ ≤ R := by
  simp [box, mem_closedBall]

variable {ι : Type*} [Finite ι] {R : ℝ} {T : ι → Parameter → SlowPair → G}

/-- Choose a single nonzero interval around zero detuning for the whole
finite table, before making any choice of a two-sided itinerary. -/
theorem smooth_tube
    (hd : ∀ i, ∀ a : SlowPair, ‖a‖ ≤ R → ∀ x, ‖x‖ ≤ c.rOut →
      ContDiffAt ℝ 2 (Function.uncurry (T i)) ((0, a), x)) :
    ∃ r > 0, ∀ i, ∀ p ∈ box r R, ∀ x, ‖x‖ ≤ c.rOut →
      ContDiffAt ℝ 2 (Function.uncurry (T i)) (p, x) := by
  let K := closedBall (0 : SlowPair) R ×ˢ closedBall (0 : SlowPair) c.rOut
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hu : ∀ᶠ e : ℝ in 𝓝 0, ∀ i, ∀ y ∈ K,
      ContDiffAt ℝ 2 (Function.uncurry (T i)) ((e, y.1), y.2) := by
    refine eventually_all.mpr fun i => hK.eventually_forall_of_forall_eventually ?_
    intro y hy
    have hi := hd i y.1 (by simpa [mem_closedBall] using hy.1)
      y.2 (by simpa [mem_closedBall] using hy.2)
    let A := fun z : ℝ × SlowPair × SlowPair => ((z.1, z.2.1), z.2.2)
    have hA : Continuous A := by unfold A; fun_prop
    exact (hA.continuousAt (x := (0, y))).eventually (hi.eventually (by norm_num))
  obtain ⟨r, hr, hh⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hu
  refine ⟨r, hr, ?_⟩
  rintro i ⟨e, a⟩ hp x hx
  exact hh hp.1 i (a, x) ⟨hp.2, by simpa [mem_closedBall] using hx⟩

/-- One regularity constant suffices for the elementary increments of
both words, on every run and for all admissible sufficiently small detunings. -/
theorem uniform_table
    (hd : ∀ i, ∀ a : SlowPair, ‖a‖ ≤ R → ∀ x, ‖x‖ ≤ c.rOut →
      ContDiffAt ℝ 2 (Function.uncurry (T i)) ((0, a), x)) :
    ∃ r > 0, ∃ L ≥ 0, ∀ i, Regular (clip c (T i)) (box r R) L := by
  obtain ⟨r, hr, h⟩ := smooth_tube hd
  have hk : IsCompact (box r R) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hv : Convex ℝ (box r R) := (convex_closedBall _ _).prod (convex_closedBall _ _)
  choose L hL using fun i => clip_uniform hk hv (h i)
  obtain ⟨M, hM⟩ := (Set.finite_range L).bddAbove
  exact ⟨r, hr, max 0 M, le_max_left _ _, fun i =>
    (hL i).mono ((hM (Set.mem_range_self i)).trans (le_max_right _ _))⟩

end Kirchhoff.Slow.Increments
