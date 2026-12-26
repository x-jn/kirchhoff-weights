module

public import Kirchhoff.Slow.EndpointChart
public import Kirchhoff.Slow.EndpointModel
public import Kirchhoff.Slow.RawLanding
public import Kirchhoff.Slow.WordAxis

@[expose] public section

/-!
# Splitting at the ends of a matched orbit

Both steps in the comparison use genuine section maps. The first
comparison removes the translated frames. The second reads the free
physical pairs after the signed three-mode flow. On the distinguished
planes the latter comparison recovers two area-preserving blocks.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Kirchhoff.Slow.Endpoint

open Hyperbolic
open PhysicalLift (pack order axis)
open Section (Side)

variable {s : Side} {right : Bool} {ε : ℝ} {z : Phase}

/-- Direct embedding of the four unframed coordinates. -/
def natural (s : Side) (right : Bool) (ε : ℝ) (z : Phase) : Triple :=
  pack (order s right) (Rotation.lift ε (Section.embed s Flight.β Flight.level (ε,z)))

/-- An auxiliary affine frame is canceled exactly. -/
private theorem lower_params (ε : ℝ) (z : Phase) :
    params ε 0 (RawOrbit.lower 0 0 z) = (ε,z) := by
  simp [RawOrbit.lower,params]

theorem natural_eq (s : Side) (right : Bool) (ε : ℝ) :
    natural s right ε = marked s right Flight.β Flight.level ε 0 ∘ RawOrbit.lower 0 0 := by
  funext z
  rw [Function.comp_apply,marked,lifted,lower_params]
  rfl

theorem natural_smooth (right : Bool)
    (hv : Section.Valid s Flight.β Flight.level (ε,z)) :
    ContDiffAt ℝ 2 (natural s right ε) z := by
  have hd : ContDiff ℝ 2 (RawOrbit.lower 0 0) :=
    ((((FastFlight.coords_smooth _).of_le (by simp)).comp contDiff_fst).sub contDiff_const).prodMk
      ((Increments.reflectVelocity.contDiff.sub contDiff_const).comp contDiff_snd)
  rw [natural_eq]
  exact (marked_smooth right (by rw [lower_params]; exact hv)).comp z hd.contDiffAt

theorem natural_value (s : Side) (right : Bool) (ε : ℝ) (z : Phase) :
    sectionValue (weight s) (natural s right ε z) = 0 := by
  rw [natural_eq, Function.comp_apply, marked_value]

theorem natural_energy (right : Bool)
    (hv : Section.Valid s Flight.β Flight.level (ε,z)) :
    Modal.energy Flight.β (natural s right ε z) = Flight.level := by
  rw [natural,PhysicalLift.energy_pack]
  exact hv.fixed

theorem natural_axis (s : Side) (ε : ℝ) (ha : z.2 = axis right) :
    natural s right ε z =
      (![Section.root s Flight.β Flight.level (ε,z),z.1.1,0],![0,z.1.2,0]) := by
  rcases z with ⟨a,b⟩
  change b = _ at ha
  subst b
  exact PhysicalLift.pack_axis _ _ _ _ _

theorem natural_nonzero (ha : z.2 = axis right)
    (hv : Section.Valid s Flight.β Flight.level (ε,z)) :
    (natural s right ε z).1 0 ≠ 0 := by
  rw [natural_axis s ε ha]
  exact hv.positive.ne'

theorem natural_read (s : Side) (ε : ℝ) (ha : z.2 = axis right) :
    (read ∘ natural s right ε) z = (z.1,0) := by
  rw [Function.comp_apply,natural_axis s ε ha]
  rfl

/-- The differential takes unframed coordinates to the physical pairs. -/
theorem natural_coordinate (hε : ε ≠ 0) (ha : z.2 = axis right)
    (hv : Section.Valid s Flight.β Flight.level (ε,z)) :
    ∃ J : Phase ≃L[ℝ] Phase,
      HasFDerivAt (read ∘ natural s right ε) J.toContinuousLinearMap z := by
  have hloc : Section.Valid s Flight.β Flight.level (params ε 0 (RawOrbit.lower 0 0 z)) := by
    rw [lower_params]
    exact hv
  have hlow : RawOrbit.lower 0 0 z = (Certificate.Symbolic.coords 0 z.1,pole right) := by
    simp only [RawOrbit.lower, sub_zero, ha, pole]
  rw [hlow] at hloc
  let T := tangent hε hloc
  have hd : HasFDerivAt (free s right Flight.β Flight.level ε 0) T.toContinuousLinearMap
      (RawOrbit.lower 0 0 z) := by
    rw [hlow]
    exact tangent_derivative hε hloc
  refine ⟨(RawOrbit.transport 0).symm.trans T, ?_⟩
  rw [natural_eq]
  exact hd.comp z (RawOrbit.d_lower 0 0 z)


/-- The three frequencies used by the actual lifted hit are positive. -/
theorem freq_ne_zero (s : Side) (right : Bool) (ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : Fin 3) :
    PhysicalLift.frequencies (order s right) (Flight.ν s) (Flight.μ s) δ ε k ≠ 0 := by
  have hν : 0 < Flight.ν s := by
    cases s <;> norm_num [Flight.ν,PlanarArc.index,Certificate.Physical.frequencies]
  have hμ : 0 < Flight.μ s := by
    cases s <;> norm_num [Flight.μ,PlanarArc.index,PlanarArc.other,Certificate.Physical.frequencies]
  unfold PhysicalLift.frequencies
  generalize order s right k = a
  fin_cases a <;> exact ne_of_gt (by simp; positivity)

/-- The ordinary four-dimensional section map, without any frame
or origin translation. -/
def nextPoint (s : Side) (δ ε : ℝ) (i : Itinerary.Node) (z : Phase) : Phase :=
  (Flight.step s δ i (ε,z)).2

theorem landing_blocks {δ : ℝ} (hδ : 0 ≤ δ) {i : Itinerary.Node} {J K : Phase ≃L[ℝ] Phase}
    (hl : ∀ᶠ u in 𝓝 z, Flight.Landing s δ i (ε,u))
    (ha : z.2 = axis right) (hb : (nextPoint s δ ε i z).2 = axis right)
    (hv : Section.Valid s Flight.β Flight.level (ε,nextPoint s δ ε i z))
    (hJ : HasFDerivAt (read ∘ natural s right ε) J.toContinuousLinearMap z)
    (hK : HasFDerivAt (read ∘ natural s right ε) K.toContinuousLinearMap (nextPoint s δ ε i z))
    (hd : DifferentiableAt ℝ (nextPoint s δ ε i) z) :
    Blocks (rebase J K (fderiv ℝ (nextPoint s δ ε i) z)) := by
  have h := hl.self_of_nhds
  have ht : DifferentiableAt ℝ (fun u => Flight.duration s δ (ε,u)) z :=
    (h.timeSmooth.differentiableAt (by simp)).comp z
      ((differentiableAt_const ε).prodMk differentiableAt_id)
  refine rebase_blocks (freq_ne_zero s right ε hδ) (PhysicalLift.signs_sq (order s right) s i)
    (natural_smooth right h.valid) ht (natural_read s ε ha) hJ hK hd
    (hl.mono fun _ hl' => natural_energy right hl'.valid)
    (natural_nonzero ha h.valid) (natural_nonzero hb hv)
    (natural_value s right ε) (natural_value s right ε) ?_
  filter_upwards [hl] with u hu
  exact (hu.physical (order s right)).symm

/-- The actual periodic derivative in the angular section has two
contracting and two expanding directions. -/
theorem signed_period_split {δ : ℝ} {c : ℤ → Itinerary.Node} {x : ℤ → Phase}
    (hδ : 0 ≤ δ) (hε : ε ≠ 0) {N : ℕ} (hN : 0 < N)
    (hp : Periodic c (N:ℤ)) (hx : Periodic x (N:ℤ))
    (ha : ∀ i, (x i).2 = axis right)
    (hl : ∀ i, ∀ᶠ u in 𝓝 (x i), Flight.Landing s δ (c i) (ε,u))
    (hr : ∀ i, x (i+1) = nextPoint s δ ε (c i) (x i))
    (hd : ∀ i, DifferentiableAt ℝ (nextPoint s δ ε (c i)) (x i))
    (hk : NoKernel (fun i => fderiv ℝ (nextPoint s δ ε (c i)) (x i))) :
    Split (product (fun i => fderiv ℝ (nextPoint s δ ε (c i)) (x i)) N) := by
  have hv (i : ℤ) : Section.Valid s Flight.β Flight.level (ε,x i) :=
    (hl i).self_of_nhds.valid
  choose J hJ using fun i => natural_coordinate hε (ha i) (hv i)
  have hper : Periodic J (N:ℤ) := by
    intro i
    have h₁ := hJ (i+N)
    rw [hx] at h₁
    exact ContinuousLinearEquiv.ext <| funext fun v => DFunLike.congr_fun (h₁.unique (hJ i)) v
  let A : ℤ → Matrix₄ := fun i => fderiv ℝ (nextPoint s δ ε (c i)) (x i)
  let B := fun i : ℤ => rebase (J i) (J (i+1)) (A i)
  have hB (i : ℤ) : Blocks (B i) := by
    have h₂ := ha (i+1)
    have h₃ := hv (i+1)
    have h₄ := hJ (i+1)
    rw [hr] at h₂ h₃ h₄
    exact landing_blocks hδ (hl i) (ha i) h₂ h₃ (hJ i) h₄ (hd i)
  have hpB : Periodic B (N:ℤ) := by
    intro i
    simp only [B,A, show i + (N:ℤ) + 1 = i + 1 + N by omega,hper i,hper (i+1),hp i,hx i]
  have hc (i : ℤ) (v : Phase) : B i (J i v) = J (i+1) (A i v) :=
    rebase_on _ _ _ _
  have hsplit : Split (product B N) :=
    (hk.split_physical J hN hper hc hB hN hpB).1
  exact hsplit.periodic_conjugate J hc hper

end Kirchhoff.Slow.Endpoint


namespace Kirchhoff.Slow.WordSolvers

open Cascade ArcWord Chain Endpoint Schedule
open Estimate (Route)

set_option maxRecDepth 4096

variable {h : Certificate.Symbolic.AllRows} {j : Letter} {c f : ContDiffBump (0 : ℝ)}
  {ε m C J : ℝ} (P : Matched h j c f ε m C J)

/-- The derivative in `(Y, θ, ℓ)`, before reading physical free pairs. -/
abbrev physicalJac (r : Route) (i : ℤ) :=
  fderiv ℝ (physicalMap j ε ((input h j).path ε r i)) (P.physical r i)

/-- The same two-by-two splitting holds for both unframed and centered
coordinates. -/
theorem physical_split (r : Route) (right : Bool) {N : ℕ} (hN : 0 < N)
    (hp : Periodic ((input h j).path ε r) (N:ℤ)) (hx : Periodic (P.physical r) (N:ℤ))
    (ha : ∀ i, (P.physical r i).2 = PhysicalLift.axis right)
    (hl : ∀ i, ∀ᶠ z in 𝓝 (P.physical r i),
      Flight.Landing (side j) (offset j) ((input h j).path ε r i) (ε,z)) :
    Split (product (physicalJac P r) N) ∧ Split (product (P.jac r) N) := by
  obtain ⟨_,hi⟩ := physical_inverse P r
  have ho : 0 ≤ offset j := by cases j <;> norm_num [offset]
  have hs : Split (product (physicalJac P r) N) :=
    signed_period_split ho P.small.pos.ne' hN hp hx ha hl (physical_advances P r)
      (physical_differentiable P r) hi.kernel
  exact ⟨hs, P.split_of_raw rfl (G := fun _ => Flight.increment (side j) (offset j))
    (fun _ _ _ => rfl) r hp hs⟩

namespace Cutoff

variable (b : Cutoff h j) (Q : Matched h j b.c b.f ε m C J)

theorem issuer_on_axis (i : ℤ) :
    (Q.physical .issuer i).2 = PhysicalLift.axis false := by
  have hs := (Q.distinguished .issuer (fun _ => rfl) (b.issuer_zero Q)).2
  rw [Q.physical_eq]
  exact (congrArg Increments.unphase (hs i)).trans FastFlight.unphase_issuer

theorem receiver_on_axis (i : ℤ) :
    (Q.physical .receiver i).2 = PhysicalLift.axis true := by
  have hs := (Q.distinguished .receiver (fun _ => rfl) (b.receiver_zero Q)).2
  rw [Q.physical_eq]
  exact (congrArg Increments.unphase (hs i)).trans FastFlight.unphase_receiver

theorem issuer_split
    (hl : ∀ i, ∀ᶠ z in 𝓝 (Q.physical .issuer i),
      Flight.Landing (side j) (offset j) ((input h j).path ε .issuer i) (ε,z)) :
    Split (product (physicalJac Q .issuer) (hits (input h j).W ε past)) ∧
      Split (product (Q.jac .issuer) (hits (input h j).W ε past)) := by
  have hp := (Q.coded rfl rfl .issuer).toAligned.issuer_positive
  exact physical_split Q .issuer false (by exact_mod_cast hp)
    (Estimate.Route.issuer_period (input h j).W ε)
    (Q.issuer_physical_periodic rfl rfl (Planar.nominal h.raw_bounds) (b.issuer_zero Q))
    (b.issuer_on_axis Q) hl

theorem receiver_split
    (hr : ∀ i, ∀ᶠ z in 𝓝 (Q.physical .receiver i),
      Flight.Landing (side j) (offset j) ((input h j).path ε .receiver i) (ε,z)) :
    let I := input h j
    let N := hits I.W ε (future I.α I.L I.β I.H)
    Split (product (physicalJac Q .receiver) N) ∧ Split (product (Q.jac .receiver) N) := by
  have hp := (Q.coded rfl rfl .receiver).toAligned.receiver_positive
  exact physical_split Q .receiver true (by exact_mod_cast hp)
    (periodic_hits _ _ _ _ _ _)
    (Q.receiver_physical_periodic rfl rfl (Planar.nominal h.raw_bounds) (b.receiver_zero Q))
    (b.receiver_on_axis Q) hr

end Cutoff

end Kirchhoff.Slow.WordSolvers
