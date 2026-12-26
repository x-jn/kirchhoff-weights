module

public import Kirchhoff.Slow.FastFrame
public import Kirchhoff.Slow.CodedEstimate
public import Kirchhoff.Slow.Forced

@[expose] public section

/-!
# Undoing the cutoffs and the changes of frame

On the whole inner rectangle the matched system gives the unmodified
return in the original fast coordinates and the real angle lift.
The agreement holds on a neighborhood of each hit, so its derivative
transports the entire inhomogeneous difference equation, including
the forcing in the receiving frame.
-/

noncomputable section

namespace Kirchhoff.Slow.RawOrbit

open Filter Itinerary Certificate.Symbolic Increments Matching
open FastFlight (framed full edges absolute_inner)
open FastRemainder (Datum)
open scoped Topology

abbrev Space := Point × Point
abbrev Table := Node → Datum → Point

/-- Section return in physical fast coordinates and the real lift (θ,ℓ). -/
def raw (F G : Table) (ε : ℝ) (i : Node) (x : Space) : Space :=
  (F i (ε,x), x.2 + ε • G i (ε,x))

/-- Clipped table in absolute fast frame coordinates and pendulum coordinates. -/
def clipped (c f : ContDiffBump (0 : ℝ)) (F : Table) (T : HitTable) (ε : ℝ) :=
  full c (framed F) ε (fun i => pairStep c f T i (ε,0))

/-- Return from the centered coordinates at a hit to the original variables. -/
def lift (i : Node) (a : Point) (x : Space) : Space :=
  (chart i (x.1 + a), unphase x.2)

def lower (i : Node) (a : Point) (x : Space) : Space :=
  (coords i x.1 - a, phase x.2)

@[simp] theorem lift_lower (i : Node) (a : Point) (x : Space) :
    lift i a (lower i a x) = x := by simp [lift, lower]

@[simp] theorem lower_lift (i : Node) (a : Point) (x : Space) :
    lower i a (lift i a x) = x := by simp [lift, lower]

def signChange : Point ≃L[ℝ] Point where
  toFun := reflectVelocity
  invFun := reflectVelocity
  left_inv x := by simp
  right_inv x := by simp
  map_add' := map_add reflectVelocity
  map_smul' := map_smul reflectVelocity
  continuous_toFun := reflectVelocity.continuous
  continuous_invFun := reflectVelocity.continuous

/-- The two translations do not enter the variational equation. -/
def transport (i : Node) : Space ≃L[ℝ] Space := (frame i).prodCongr signChange

theorem d_lift (i : Node) (a : Point) (x : Space) :
    HasFDerivAt (lift i a) (transport i).toContinuousLinearMap x := by
  exact ((chart_derivative i _).comp x ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).add_const a)).prodMk
    ((d_unphase _).comp x hasFDerivAt_snd)

theorem d_lower (i : Node) (a : Point) (x : Space) :
    HasFDerivAt (lower i a) (transport i).symm.toContinuousLinearMap x := by
  exact (((coords_derivative i _).comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).sub_const a).prodMk
    ((d_phase _).comp x hasFDerivAt_snd)

variable {c f : ContDiffBump (0 : ℝ)} {F G : Table} {T : HitTable}
  {ε : ℝ} {S : Matching.System Point Point} {p : ℤ → Node}
  {a : ℤ → Point} {x : Pair Point Point}

/-- The slow increment table uses physical slow inputs and fast frame
coordinates. Only values at the chosen detuning enter this assertion. -/
def Represents (T : HitTable) (G : Table) (ε : ℝ) : Prop :=
  ∀ i w η, T i (ε,w) η = G i (ε, chart i w, η)

theorem lift_clipped (hT : Represents T G ε) (F : Table) (i j : Node) (w η : Point)
    (hw : ‖w‖ ≤ f.rIn) (hη : ‖η‖ ≤ c.rIn) :
    lift j 0 (clipped c f F T ε (i,j) (w,η)) =
      raw F G ε i (chart i w, unphase η) := by
  have hstep := phase_step (ε := ε) (T i (ε,w)) (unphase η)
  rw [phase_unphase, hT] at hstep
  have ht := congrArg unphase hstep
  rw [unphase_phase] at ht
  simp only [lift, clipped, full, absolute_inner _ _ _ _ hη, framed, add_zero,
    chart_coords, pairStep_inner (x := (w,η)) hw hη, zero_add, raw]
  exact Prod.ext rfl ht.symm


/-- The original four coordinates at all elementary times. -/
def trajectory (S : Matching.System Point Point) (p : ℤ → Node)
    (a : ℤ → Point) (ε : ℝ) (x : Pair Point Point) (i : ℤ) : Space :=
  lift (p i) (a i) (S.point ε x i)

def Inside (S : Matching.System Point Point) (a : ℤ → Point)
    (c f : ContDiffBump (0 : ℝ)) (ε : ℝ) (x : Pair Point Point) : Prop :=
  ∀ i, ‖x.1 i + a i‖ < f.rIn ∧ ‖S.slowAt ε x i‖ < c.rIn

set_option maxRecDepth 4096

section Transfer

variable (hc : S.Centered ε a (FastFlight.edges p) (clipped c f F T ε)) (hT : Represents T G ε)

include hc hT

theorem lift_hit (i : ℤ) {u : Space} (hw : ‖u.1 + a i‖ ≤ f.rIn) (hη : ‖u.2‖ ≤ c.rIn) :
    lift (p (i+1)) (a (i+1)) (S.hit ε i u) =
      raw F G ε (p i) (lift (p i) (a i) u) := by
  have hh := congrArg (lift (p (i+1)) 0) (hc i u)
  have hk := lift_clipped hT F (p i) (p (i+1)) _ _ hw hη
  rw [show u + (a i, (0:Point)) = (u.1 + a i, u.2) from Prod.ext rfl (add_zero _)] at hh
  simp only [lift, Prod.fst_add, Prod.snd_add, add_zero, FastFlight.edges] at hh hk
  exact hh.trans hk

variable (hin : Inside S a c f ε x)
include hin

theorem advances (hs : S.Solves ε x) (i : ℤ) :
    trajectory S p a ε x (i+1) = raw F G ε (p i) (trajectory S p a ε x i) := by
  unfold trajectory
  rw [(S.solves_iff_hit ε x).mp hs]
  exact lift_hit hc hT i (hin i).1.le (hin i).2.le

/-- Local agreement suffices: no extension of the raw map outside the
inner rectangles has to be regular. -/
theorem germ (i : ℤ) :
    raw F G ε (p i) =ᶠ[𝓝 (trajectory S p a ε x i)]
      (lift (p (i+1)) (a (i+1)) ∘ S.hit ε i) ∘ lower (p i) (a i) := by
  have h := (d_lower (p i) (a i) (trajectory S p a ε x i)).continuousAt
  have hz : lower (p i) (a i) (trajectory S p a ε x i) = S.point ε x i :=
    lower_lift _ _ _
  have hw : ‖(lower (p i) (a i) (trajectory S p a ε x i)).1 + a i‖ < f.rIn :=
    by rw [hz]; exact (hin i).1
  have hη : ‖(lower (p i) (a i) (trajectory S p a ε x i)).2‖ < c.rIn :=
    by rw [hz]; exact (hin i).2
  filter_upwards [(h.fst.add (continuousAt_const (y := a i))).norm.eventually (gt_mem_nhds hw),
      h.snd.norm.eventually (gt_mem_nhds hη)] with y hy hy'
  rw [Function.comp_apply, Function.comp_apply,
    lift_hit hc hT i (u := lower (p i) (a i) y) hy.le hy'.le, lift_lower]


variable (hd : ∀ i, DifferentiableAt ℝ (S.hit ε i) (S.point ε x i))
include hd

/-- Both frame indices are essential, including the last hit of a word. -/
theorem derivative (i : ℤ) :
    HasFDerivAt (raw F G ε (p i))
      (((transport (p (i+1))).toContinuousLinearMap.comp
        (fderiv ℝ (S.hit ε i) (S.point ε x i))).comp
          (transport (p i)).symm.toContinuousLinearMap)
      (trajectory S p a ε x i) := by
  apply HasFDerivAt.congr_of_eventuallyEq _ (germ hc hT hin i)
  apply HasFDerivAt.comp _ _ (d_lower _ _ _)
  rw [trajectory, lower_lift]
  exact (d_lift _ _ _).comp _ (hd i).hasFDerivAt

theorem inverse {K : ℝ}
    (hi : Bilateral.HasInverse (fun i => fderiv ℝ (S.hit ε i) (S.point ε x i))
      (fun _ => 1) K) :
    ∃ N, Bilateral.HasInverse
      (fun i => fderiv ℝ (raw F G ε (p i)) (trajectory S p a ε x i))
      (fun _ => 1) N := by
  obtain ⟨C,hC,hf,hg⟩ := Bilateral.finite_frame_bound transport
  refine ⟨_, hi.changeFrame (fun _ => zero_le_one) (fun i => transport (p i))
    hC (fun i => hf (p i)) (fun i => hg (p i)) ?_⟩
  intro n u
  rw [(derivative hc hT hin hd n).fderiv]
  simp

/-- No regularity at a limit of the matched points is needed for this
bound. The frame and its inverse are chosen from finite tables. -/
theorem bounded {R : ℝ}
    (hR : ∀ i, ‖fderiv ℝ (S.hit ε i) (S.point ε x i)‖ ≤ R) :
    ∃ N, ∀ i, ‖fderiv ℝ (raw F G ε (p i)) (trajectory S p a ε x i)‖ ≤ N := by
  obtain ⟨C,hC,hf,hg⟩ := Bilateral.finite_frame_bound transport
  have hR' := (norm_nonneg _).trans (hR 0)
  refine ⟨C * R * C, fun i => ?_⟩
  rw [(derivative hc hT hin hd i).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ?_ (hg (p i)) (norm_nonneg _) (mul_nonneg hC hR'))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hf _) (hR _) (norm_nonneg _) hC)

end Transfer


open Metric in
/-- The planar derivatives have a common bound, on all directed edges
and all possible nominal centers. -/
theorem nominal_bound :
    ∃ R : ℝ, ∀ ij : FastFlight.Label, ∀ z : Point, ‖z‖ ≤ Certificate.Section.radius →
      ‖fderiv ℝ (FastFlight.H ij) z‖ ≤ R := by
  obtain ⟨W,hW,h⟩ := FastFlight.enlargement
  have h₀ (ij : FastFlight.Label) : ∃ R : ℝ, ∀ z : Point, ‖z‖ ≤ Certificate.Section.radius →
      ‖fderiv ℝ (FastFlight.H ij) z‖ ≤ R := by
    have hd : ContinuousOn (fderiv ℝ (FastFlight.H ij))
        (closedBall (0 : Point) Certificate.Section.radius) := by
      intro z hz
      have hz' : ‖z‖ ≤ W := (show ‖z‖ ≤ Certificate.Section.radius by
        simpa [mem_closedBall] using hz).trans hW.le
      exact ((FastFlight.H_smooth ij (h ij.1 z hz').1).continuousAt_fderiv
        (by simp)).continuousWithinAt
    obtain ⟨R,hR⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hd
    exact ⟨R, fun z hz => hR z (by simpa [mem_closedBall] using hz)⟩
  choose R hR using h₀
  obtain ⟨B,hB⟩ := (Set.finite_range R).bddAbove
  exact ⟨B, fun ij z hz => (hR ij z hz).trans (hB (Set.mem_range_self ij))⟩

end Kirchhoff.Slow.RawOrbit
