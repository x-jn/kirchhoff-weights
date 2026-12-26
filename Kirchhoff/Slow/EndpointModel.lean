module

public import Kirchhoff.Slow.RawMatching
public import Kirchhoff.Slow.TranslatedLimits

@[expose] public section

/-!
# The three coded solutions in absolute coordinates

The physical nominal reference is obtained by undoing the fast frame.
Consequently the centered system, in its own frame, uses the directed
edge table at every elementary hit. The same interval of detunings and
the same bounds cover all three routes.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Kirchhoff.Slow.Estimate.Route.Input

open Itinerary (Node)
open Certificate.Symbolic (chart edge)
open Matching Increments Schedule

def reference (I : Input) (ε : ℝ) (r : Route) (i : ℤ) : Point :=
  chart (I.path ε r i) (I.base ε r i)

@[simp] theorem framed_reference (I : Input) (ε : ℝ) (r : Route) :
    framed (I.path ε r) (I.reference ε r) = I.base ε r := by
  funext i
  exact Certificate.Symbolic.coords_chart _ _

namespace Prepared

variable {I : Input} {c f : ContDiffBump (0 : ℝ)} {V : FastTable} {T : HitTable}
  {ε m C J : ℝ} (P : I.Prepared c f V T ε m C J)
  (hG : I.G = edge Certificate.Physical.returnMap)
  (hR : I.R = Certificate.Section.radius)
  (ht : Planar.Tested Certificate.Physical.returnMap)

/-- The actual point in the local frame, before subtracting the
nominal reference. -/
abbrev full (r : Route) := (P.system r).fullPoint ε (P.solution r) (I.base ε r)

abbrev jac (r : Route) := (P.system r).jacobian ε (P.solution r)

theorem physical_full (r : Route) (i : ℤ) :
    P.physical r i = RawOrbit.lift (I.path ε r i) 0 (P.full r i) := by
  simp only [physical_eq, full, System.fullPoint, System.point, RawOrbit.lift,
    Prod.fst_add, Prod.snd_add, add_zero]

theorem kernel (r : Route) : Endpoint.NoKernel (P.jac r) := by
  obtain ⟨U,G,hU,hG'⟩ := P.solvers r
  exact (P.bounds r).kernel U G hU hG' P.small P.wide (P.box r) (P.solves r)

include hG hR

set_option maxRecDepth 4096 in
theorem coded (r : Route) :
    Coded r I.W I.α I.L I.β I.H I.p ε Certificate.Physical.returnMap
      (FastFlight.full c V ε (fun i => pairStep c f T i (ε,0)))
      (I.reference ε r) (P.system r) := by
  refine ⟨I.aligned _ _ _ _ P.fits r,?_,?_⟩
  · have ho := I.orbit (I.σ ε r)
    rw [hG, hR] at ho
    exact Certificate.Symbolic.fromFrame ho
  · change (P.system r).Centered ε (framed (I.path ε r) (I.reference ε r))
      (FastFlight.edges (I.path ε r)) _
    rw [I.framed_reference]
    exact P.centered hG r

include ht

set_option maxRecDepth 4096 in
theorem repeats (r : Route) {N : ℤ} {q : Point}
    (hn : Function.Periodic (I.path ε r) N)
    (hp : ∀ k, I.origin r k = q) (hb : ∀ i z, (P.system r).B i (z,q) = 0) :
    Function.Periodic (P.full r) N ∧ Function.Periodic (P.jac r) N := by
  obtain ⟨ha,hy,hh⟩ := (P.coded hG hR r).point_periodic ht hn hp hb (P.solve r)
    (P.box r) (P.solves r) (P.distinguished r hp hb).1
  change Function.Periodic (framed (I.path ε r) (I.reference ε r)) N at ha
  rw [I.framed_reference] at ha
  exact ⟨System.fullPoint_periodic hy ha, periodic_jacobian (P.bounds r) (P.box r) hy hh⟩


theorem issuer_periodic
    (hb : ∀ i z, (P.system issuer).B i (z,Pendulum.left) = 0) :
    Function.Periodic (P.full issuer) (hits I.W ε past : ℤ) :=
  (P.repeats hG hR ht issuer (issuer_period I.W ε) (fun _ => rfl) hb).1

theorem receiver_periodic
    (hb : ∀ i z, (P.system receiver).B i (z,0) = 0) :
    Function.Periodic (P.full receiver) (hits I.W ε (future I.α I.L I.β I.H) : ℤ) :=
  (P.repeats hG hR ht receiver (periodic_hits I.W I.α I.L I.β I.H ε) (fun _ => rfl) hb).1

omit hG hR ht in
theorem physical_periodic {r : Route} {N : ℤ} (hn : Function.Periodic (I.path ε r) N)
    (hp : Function.Periodic (P.full r) N) :
    Function.Periodic (P.physical r) N := by
  intro i
  rw [physical_full, hn, hp, physical_full]

theorem issuer_physical_periodic
    (hb : ∀ i z, (P.system issuer).B i (z,Pendulum.left) = 0) :
    Function.Periodic (P.physical issuer) (hits I.W ε past : ℤ) :=
  P.physical_periodic (issuer_period I.W ε) (P.issuer_periodic hG hR ht hb)

theorem receiver_physical_periodic
    (hb : ∀ i z, (P.system receiver).B i (z,0) = 0) :
    Function.Periodic (P.physical receiver) (hits I.W ε (future I.α I.L I.β I.H) : ℤ) :=
  P.physical_periodic (periodic_hits I.W I.α I.L I.β I.H ε)
    (P.receiver_periodic hG hR ht hb)

omit hR ht

variable {F G : RawOrbit.Table} (Q : I.Prepared c f (FastFlight.framed F) T ε m C J)
  (hT : RawOrbit.Represents T G ε)
include hT

/-- Derivatives in the free frame conjugate the recurrence to derivatives
in planar section and lifted angular coordinates. -/
theorem raw_derivative (r : Route) (i : ℤ) (v : Four) :
    fderiv ℝ (RawOrbit.raw F G ε (I.path ε r i)) (Q.physical r i)
        (RawOrbit.transport (I.path ε r i) v) =
      RawOrbit.transport (I.path ε r (i+1)) (Q.jac r i v) := by
  have hd := RawOrbit.derivative (Q.centered hG r) hT (Q.inside r) (Q.hit_diff r) i
  rw [physical, hd.fderiv, ((Q.bounds r).jacobian_spec (Q.box r) i).fderiv]
  simp [jac]

/-- Transfer a split for an entire period back to the translated
coordinates of the matching problem. -/
theorem split_of_raw (r : Route) {N : ℕ} (hn : Function.Periodic (I.path ε r) (N:ℤ))
    (hs : Endpoint.Split (Endpoint.product
      (fun i => fderiv ℝ (RawOrbit.raw F G ε (I.path ε r i)) (Q.physical r i)) N)) :
    Endpoint.Split (Endpoint.product (Q.jac r) N) :=
  hs.periodic_conjugate (fun i => RawOrbit.transport (I.path ε r i))
    (Q.raw_derivative hG hT r) (hn.comp RawOrbit.transport)


theorem hit_smooth (r : Route) (i : ℤ)
    (h : ContDiffAt ℝ 1 (RawOrbit.raw F G ε (I.path ε r i)) (Q.physical r i)) :
    ContDiffAt ℝ 1 ((Q.system r).hit ε i) ((Q.system r).point ε (Q.solution r) i) := by
  let p := I.path ε r
  let b := I.base ε r
  let x := (Q.system r).point ε (Q.solution r) i
  have hx : Q.physical r i = RawOrbit.lift (p i) (b i) x := rfl
  rw [hx] at h
  have hl : ContDiff ℝ 1 (RawOrbit.lift (p i) (b i)) :=
    (((FastFlight.chart_smooth _).of_le (by simp)).comp (contDiff_fst.add contDiff_const)).prodMk
      ((reflectVelocity.contDiff.add contDiff_const).comp contDiff_snd)
  have hd : ContDiff ℝ 1 (RawOrbit.lower (p (i+1)) (b (i+1))) :=
    ((((FastFlight.coords_smooth _).of_le (by simp)).comp contDiff_fst).sub contDiff_const).prodMk
      ((reflectVelocity.contDiff.sub contDiff_const).comp contDiff_snd)
  apply (hd.contDiffAt.comp x (h.comp x hl.contDiffAt)).congr_of_eventuallyEq
  have hw : ‖x.1 + b i‖ < f.rIn := (Q.inside r i).1
  have hη : ‖x.2‖ < c.rIn := (Q.inside r i).2
  filter_upwards [((continuousAt_fst.add (continuousAt_const (y := b i))).norm.eventually
      (gt_mem_nhds hw)), continuousAt_snd.norm.eventually (gt_mem_nhds hη)] with y hy hy'
  rw [Function.comp_apply,Function.comp_apply,
      ← RawOrbit.lift_hit (Q.centered hG r) hT i (u := y) hy.le hy'.le, RawOrbit.lower_lift]

end Prepared
end Kirchhoff.Slow.Estimate.Route.Input
