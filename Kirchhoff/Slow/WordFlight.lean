module

public import Kirchhoff.Slow.WordMargins
public import Kirchhoff.Slow.FlightLinks
public import Kirchhoff.Slow.WordMatching

@[expose] public section

/-!
# Identification of the matched end planes

The invariant plane is tested only at the fast positions of the matched
solution. Replacing its retained slow deviations by zero leaves the
slow row fixed there. The weighted contraction then forces the original
slow deviations to vanish too. This avoids any conditions outside the
certified rectangles, even in the transition region of a cutoff.
-/

noncomputable section

namespace Kirchhoff.Slow.WordSolvers

open Kirchhoff.Itinerary Kirchhoff.Cascade
open Kirchhoff.Certificate Kirchhoff.Certificate.Symbolic
open Matching Estimate Chain Increments

section Distinguished

variable {I : Route.Input} {c f : ContDiffBump (0 : ℝ)}
  {V : Route.FastTable} {T : HitTable} {ε m C J : ℝ}
  (P : I.Prepared c f V T ε m C J)

/-- When the slow row vanishes at the actual fast positions, the
constant reference point is attained at every elementary visit. -/
theorem fixed_slow (r : Route) {q : Plane}
    (hp : ∀ k, I.origin r k = q)
    (hb : ∀ i, (P.system r).B i ((P.solution r).1 i, q) = 0) :
    (P.solution r).2 = 0 ∧ ∀ i, (P.system r).slowAt ε (P.solution r) i = q := by
  let S := P.system r
  let x := P.solution r
  let y : Matching.Pair Plane Plane := (x.1,0)
  have hx : Box ε m x := P.box r
  have hz : Box ε m (0 : Matching.Pair Plane Plane) :=
    box_zero (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx.2) P.small.pos) P.small.pos.le
  have hy : Box ε m y := ⟨hx.1, hz.2⟩
  have hp' : ∀ k, S.p k = q := hp
  have hb' : ∀ i, S.B i (y.1 i, q) = 0 := hb
  have hv (k : ℤ) (n : ℕ) : S.visit ε y k n = q := by
    induction n with
    | zero => simp [Matching.System.visit_zero, hp', y]
    | succ n ih => rw [Matching.System.visit_succ, ih, Matching.System.step, hb', smul_zero, add_zero]
  have hr := (P.bounds r).residuals P.small.pos.le P.small.le_one
  obtain ⟨U,G,hU,hG⟩ := P.solvers r
  have hu : hr.update U G hz x = x := (hr.fixed_iff U G hz hx).mpr (P.solves r)
  have hv' : (hr.update U G hz y).2 = 0 := by
    rw [hr.update_eq U G hz hy]
    have hz' : (hr.rhs hz y hy).2 = 0 := by
      apply BoundedContinuousFunction.ext
      intro k
      change S.slowRHS ε y (k - 1) = 0
      rw [Matching.System.slowRHS, hv, hp']
      simp [y]
    exact (congrArg G.op hz').trans (map_zero _)
  have hd := (hr.estimates U G hz hU hG).diff x y hx hy
  rw [hu] at hd
  have hxy : x = y := by
    apply sub_eq_zero.mp
    apply Rows.zero _ P.small
    constructor
    · have h₁ : (x-y).1 = 0 := sub_self _
      conv_lhs => rw [h₁, norm_zero]
      exact (norm_nonneg _).trans hd.1
    · have h₂ : (x - y).2 = (x - hr.update U G hz y).2 := by
        simp only [Prod.snd_sub, hv']; rfl
      conv_lhs => rw [h₂]
      exact hd.2
  change x.2 = 0 ∧ ∀ i, S.slowAt ε x i = q
  rw [hxy]
  exact ⟨rfl, fun i ↦ hv _ _⟩

end Distinguished


set_option maxRecDepth 4096

variable {h : AllRows} {j : Letter} {c f : ContDiffBump (0 : ℝ)} {ε m C J : ℝ}
  (P : (input h j).Prepared c f (FastFlight.T (ArcWord.side j) (offset j))
    (ArcWord.table (ArcWord.side j) (offset j)) ε m C J)

theorem position_le (hf : Fits h m ε) (r : Route) (i : ℤ) :
    ‖(input h j).base ε r i + (P.solution r).1 i‖ ≤ Certificate.Section.radius :=
  (hf _ i _ (((P.solution r).1.norm_coe_le_norm i).trans (P.box r).1)).le

/-- Both signs of the active frequency are handled by the same
distinguished-axis identity for the physical flight. -/
theorem fixed_axis (hf : Fits h m ε) (r : Route) {q : Plane} (right : Bool)
    (hp : ∀ k, (input h j).origin r k = q)
    (he : unphase q = PhysicalLift.axis right) :
    (P.solution r).2 = 0 ∧ ∀ i, (P.system r).slowAt ε (P.solution r) i = q := by
  apply fixed_slow P r hp
  intro i
  let σ := (input h j).σ ε r
  let a := (input h j).base ε r
  let x := (P.solution r).1 i
  have hx : ‖x + a i‖ ≤ Certificate.Section.radius := by
    rw [add_comm]
    exact position_le P hf r i
  have hi := Flight.increment_axis (ArcWord.side j) right (offset j) ε
    (active_pos j right ε 0) (chart_inBox (i := labels σ i) hx)
  change centeredStep c f (ArcWord.table (ArcWord.side j) (offset j)) σ a ε i (x,q) = 0
  simp only [centeredStep, pairStep, cutTable, clip, translated, ArcWord.table,
    zero_add, he, hi, map_zero, smul_zero]

theorem issuer_fixed (hf : Fits h m ε) :
    (P.solution .issuer).2 = 0 ∧
      ∀ i, (P.system .issuer).slowAt ε (P.solution .issuer) i = Pendulum.left :=
  fixed_axis P hf .issuer false (fun _ ↦ rfl) FastFlight.unphase_issuer

theorem receiver_fixed (hf : Fits h m ε) :
    (P.solution .receiver).2 = 0 ∧
      ∀ i, (P.system .receiver).slowAt ε (P.solution .receiver) i = 0 :=
  fixed_axis P hf .receiver true (fun _ ↦ rfl) FastFlight.unphase_receiver


/-- The fast coordinates back in the physical chart. -/
def point (r : Route) :=
  corrected h ((input h j).σ ε r) (P.solution r).1

theorem axis_orbit (hf : Fits h m ε) (r : Route) {F : SectionMap} {q : Plane}
    (hs : ∀ i, (P.system r).slowAt ε (P.solution r) i = q)
    (ha : ∀ ij : FastFlight.Label, ∀ a, ‖a‖ ≤ Certificate.Section.radius →
      FastFlight.T (ArcWord.side j) (offset j) ij (ε, a, q) = edge F ij.1 ij.2 a) :
    SectionOrbit F ((input h j).path ε r) (point P r) := by
  let I := input h j
  let T (i : ℤ) := FastFlight.T (ArcWord.side j) (offset j) (I.path ε r i,I.path ε r (i+1))
  refine hf.sectionOrbit_of_lift (σ := I.σ ε r) (T := T) (c := c)
    (P.box r) (P.solves r) rfl (fun _ ↦ rfl)
    (fun i ↦ (P.uncut r _ (P.box r) i).2.le) ?_
  intro i
  rw [hs]
  exact ha (I.path ε r i,I.path ε r (i+1)) _ (position_le P hf r i)

theorem issuer_orbit (hf : Fits h m ε) :
    SectionOrbit (Nearby.returnMap (before (dilation ε) j))
      ((input h j).path ε .issuer) (point P .issuer) :=
  axis_orbit P hf .issuer (issuer_fixed P hf).2 (fun ij _ ↦ fast_before j ε ij)

theorem receiver_orbit (hf : Fits h m ε) :
    SectionOrbit (Nearby.returnMap (after (dilation ε) j))
      ((input h j).path ε .receiver) (point P .receiver) :=
  axis_orbit P hf .receiver (receiver_fixed P hf).2 (fun ij _ ↦ fast_after j ε ij)

theorem issuer_left (hf : Fits h m ε) :
    SectionOrbit (Nearby.returnMap (before (dilation ε) j)) (left j) (point P .issuer) :=
  issuer_orbit P hf

theorem receiver_right (hf : Fits h m ε) :
    SectionOrbit (Nearby.returnMap (after (dilation ε) j))
      (right j (count h j (high j) ε) (count h j (low j) ε)) (point P .receiver) := by
  have ho := receiver_orbit P hf
  change SectionOrbit _ (labels (Schedule.periodic (select j) (α h j) (L h j)
    (β h j) (H h j) ε)) _ at ho
  rw [periodic_eq] at ho
  exact ho

end Kirchhoff.Slow.WordSolvers
