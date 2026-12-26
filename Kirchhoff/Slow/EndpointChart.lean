module

public import Kirchhoff.Slow.Endpoint
public import Kirchhoff.Slow.PhysicalSigns
public import Kirchhoff.Slow.FastFrame
public import Kirchhoff.Slow.Quarters

@[expose] public section

/-!
# Endpoint coordinates in the physical fixed-energy section

The coded point consists of a fast frame coordinate and a pendulum
coordinate. We embed it in the actual three-mode phase space and read
the two unmarked pairs, with the absent one last. At either endpoint
this is a local change of coordinates for every nonzero detuning.
The proof keeps the dependence of the solved position on both inputs.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff
open Kirchhoff.Hyperbolic

namespace Kirchhoff.Slow.Endpoint

open Itinerary (Node)
open Section (Side)
open Increments (phase unphase reflectVelocity)
open PhysicalLift (pack order axis)

variable {s : Side} {right : Bool} {β E ε : ℝ} {i : Node} {z : Phase}

/-- The weight of the split contribution to the mark. -/
def weight : Side → ℝ
  | .low => 1
  | .high => 0

/-- The fixed pendulum point for the chosen end. -/
def pole (right : Bool) := phase (axis right)

@[simp] theorem pole_left : pole false = Pendulum.left := by
  simp [pole, axis, phase, Pendulum.left]

@[simp] theorem pole_right : pole true = 0 := by
  simp [pole, axis, phase]

@[simp] theorem unphase_pole (right : Bool) : unphase (pole right) = axis right :=
  Increments.unphase_phase _

/-- Convert an absolute frame point to the input of the energy lift. -/
def params (ε : ℝ) (i : Node) (z : Phase) : Section.Params :=
  (ε, Certificate.Symbolic.chart i z.1, unphase z.2)

def lifted (s : Side) (β E ε : ℝ) (i : Node) (z : Phase) : Rotation.State :=
  Section.embed s β E (params ε i z)

def marked (s : Side) (right : Bool) (β E ε : ℝ) (i : Node) (z : Phase) : Triple :=
  pack (order s right) (Rotation.lift ε (lifted s β E ε i z))

def free (s : Side) (right : Bool) (β E ε : ℝ) (i : Node) : Phase → Phase :=
  read ∘ marked s right β E ε i

/-- At the source and target the actual absent pair is zero. -/
theorem marked_pole (s : Side) (right : Bool) (β E ε : ℝ) (i : Node) (y : Plane) :
    marked s right β E ε i (y,pole right) =
    (![Section.root s β E (params ε i (y,pole right)),
      (Certificate.Symbolic.chart i y).1,0],
      ![0,(Certificate.Symbolic.chart i y).2,0]) := by
  unfold marked lifted Section.embed
  have h : (params ε i (y,pole right)).2 =
      (Certificate.Symbolic.chart i y,axis right) := by simp [params]
  rw [h, PhysicalLift.pack_axis]

theorem free_pole (s : Side) (right : Bool) (β E ε : ℝ) (i : Node) (y : Plane) :
    free s right β E ε i (y,pole right) = (Certificate.Symbolic.chart i y,0) := by
  rw [free, Function.comp_apply, marked_pole]
  rfl

theorem marked_value (s : Side) (right : Bool) (β E ε : ℝ) (i : Node) (z : Phase) :
    sectionValue (weight s) (marked s right β E ε i z) = 0 := by
  let w := params ε i z
  cases s <;> cases right
  · exact mark_split ε (Section.root .low β E w) w.2.2.1 w.2.2.2
  · rw [sectionValue, weight, mark_swap]
    exact mark_split ε (Section.root .low β E w) w.2.2.1 w.2.2.2
  · exact mark_single (Section.root .high β E w) _
  · exact mark_single (Section.root .high β E w) _

theorem marked_energy (right : Bool) (h : Section.Valid s β E (params ε i z)) :
    Modal.energy β (marked s right β E ε i z) = E := by
  rw [marked,PhysicalLift.energy_pack]
  exact h.fixed

theorem smooth_params (ε : ℝ) (i : Node) : ContDiff ℝ ∞ (params ε i) :=
  contDiff_const.prodMk (((FastFlight.chart_smooth i).comp contDiff_fst).prodMk
    ((reflectVelocity.contDiff.add contDiff_const).comp contDiff_snd))

theorem lifted_smooth (h : Section.Valid s β E (params ε i z)) :
    ContDiffAt ℝ 2 (lifted s β E ε i) z :=
  (h.smooth.of_le (by simp)).comp z ((smooth_params ε i).of_le (by simp)).contDiffAt

theorem large_ne_zero (h : Section.Valid s β E (params ε i z)) :
    Coordinates.sq (lifted s β E ε i z).1.1 ≠ 0 := by
  have hd := h.separated
  rw [Rotation.gap] at hd
  exact ((Coordinates.sq_nonneg _).trans_lt (sub_pos.mp hd)).ne'

theorem marked_smooth (right : Bool) (h : Section.Valid s β E (params ε i z)) :
    ContDiffAt ℝ 2 (marked s right β E ε i) z := by
  have hl := lifted_smooth h
  have hc := (Coordinates.contDiffAt_chart (ε := ε) (z := (lifted s β E ε i z).1)
    (large_ne_zero h)).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  exact (PhysicalLift.packMap (order s right)).contDiff.contDiffAt.comp z
    ((hc.comp z hl.fst).prodMk hl.snd)

theorem free_smooth (right : Bool) (h : Section.Valid s β E (params ε i z)) :
    ContDiffAt ℝ 2 (free s right β E ε i) z :=
  read.contDiff.contDiffAt.comp z (marked_smooth right h)


/-! ## The differential of the absent mode -/

/-- Projection of the mixed pair onto the absent mode. -/
def residual (right : Bool) (ε : ℝ) (z : Phase) : Plane :=
  if right then (Coordinates.chart ε z).1 else (Coordinates.chart ε z).2

theorem residual_pole (right : Bool) (ε : ℝ) (q : Plane) :
    residual right ε (q, axis right) = 0 := by
  cases right <;> simp [residual,axis]

theorem free_snd (s : Side) (right : Bool) (β E ε : ℝ) (i : Node) (z : Phase) :
    (free s right β E ε i z).2 =
      residual right ε ((lifted s β E ε i z).1.1, unphase z.2) := by
  cases s <;> cases right <;> rfl

theorem residual_differentiable (right : Bool)
    (hq : Coordinates.sq z.1 ≠ 0) (ε : ℝ) :
    DifferentiableAt ℝ (residual right ε) z := by
  have h := (Coordinates.contDiffAt_chart (ε := ε) (z := z) hq).differentiableAt (by simp)
  cases right
  · exact h.snd
  · exact h.fst

theorem residual_wedge (right : Bool) (ε : ℝ) {q : Plane}
    (hq : Coordinates.sq q ≠ 0) :
    let A := fderiv ℝ (fun η => residual right ε (q,η)) (axis right)
    wedge (A e₁) (A e₂) = ε := by
  cases right
  · exact (Coordinates.absent_determinants ε hq).1
  · exact (Coordinates.absent_determinants ε hq).2

private theorem column_kernel (A : Matrix₂) (h : wedge (A e₁) (A e₂) ≠ 0)
    {v : Plane} (hz : A v = 0) : v = 0 := by
  have he : v.1 • A e₁ + v.2 • A e₂ = 0 := by
    rw [← map_smul, ← map_smul, ← map_add]
    rw [show v.1 • e₁ + v.2 • e₂ = v by ext <;> simp [e₁,e₂], hz]
  have h₁ := congrArg (wedge (A e₂)) he
  have h₂ := congrArg (wedge (A e₁)) he
  simp only [wedge_add_right, wedge_smul_right, wedge_self, mul_zero, zero_add,
    add_zero, wedge_zero_right] at h₁ h₂
  rw [wedge_swap] at h₁
  exact Prod.ext ((mul_eq_zero.mp h₁).resolve_right (neg_ne_zero.mpr h))
    ((mul_eq_zero.mp h₂).resolve_right h)

/-- Motion of the large pair does not affect the missing pair to
first order. This includes motion through the solved position. -/
theorem residual_derivative (right : Bool) (ε : ℝ) {q : Plane}
    (hq : Coordinates.sq q ≠ 0) (v : Phase) :
    fderiv ℝ (residual right ε) (q, axis right) v =
      fderiv ℝ (fun η => residual right ε (q,η)) (axis right) v.2 := by
  have hd := (residual_differentiable (z := (q,axis right)) right hq ε).hasFDerivAt
  have h₁ := hd.comp q (hasFDerivAt_prodMk_left q (axis right))
  have hc : residual right ε ∘ (fun a => (a,axis right)) = fun _ => (0:Plane) :=
    funext (residual_pole right ε)
  rw [hc] at h₁
  have hz : fderiv ℝ (residual right ε) (q,axis right) (v.1,0) = 0 :=
    DFunLike.congr_fun (h₁.unique (hasFDerivAt_const _ _)) v.1
  have h₂ := hd.comp (axis right) (hasFDerivAt_prodMk_right q (axis right))
  change _ = fderiv ℝ (residual right ε ∘ (fun η => (q,η))) (axis right) v.2
  rw [h₂.fderiv]
  calc
    _ = fderiv ℝ (residual right ε) (q,axis right) ((v.1,0) + (0,v.2)) := by simp
    _ = _ := by rw [map_add,hz,zero_add]; rfl


variable {y : Plane}

theorem free_second (h : Section.Valid s β E (params ε i (y,pole right))) (v : Phase) :
    let q := (lifted s β E ε i (y,pole right)).1.1
    (fderiv ℝ (free s right β E ε i) (y,pole right) v).2 =
      fderiv ℝ (fun η => residual right ε (q,η)) (axis right) (reflectVelocity v.2) := by
  let q := fun z => (lifted s β E ε i z).1.1
  let x := (y,pole right)
  let f := fun z : Phase => (q z,unphase z.2)
  have hq : DifferentiableAt ℝ q x :=
    (lifted_smooth h).fst.fst.differentiableAt two_ne_zero
  have hf := hq.hasFDerivAt.prodMk
    ((Increments.d_unphase x.2).comp x hasFDerivAt_snd)
  have hd := (residual_differentiable (z := f x) right (large_ne_zero h) ε).hasFDerivAt.comp x hf
  have hv := ((free_smooth right h).differentiableAt two_ne_zero).hasFDerivAt.snd
  have he := hv.unique (hd.congr_of_eventuallyEq
    (Eventually.of_forall (free_snd s right β E ε i)))
  have he' : (fderiv ℝ (free s right β E ε i) x v).2 =
      fderiv ℝ (residual right ε) (q x, unphase (pole right))
        (fderiv ℝ q x v,reflectVelocity v.2) := DFunLike.congr_fun he v
  rw [unphase_pole, residual_derivative right ε (large_ne_zero h)] at he'
  exact he'

theorem free_internal (h : Section.Valid s β E (params ε i (y,pole right))) (u : Plane) :
    fderiv ℝ (free s right β E ε i) (y,pole right) (u,0) =
      (Certificate.Symbolic.frame i u,0) := by
  have hd := ((free_smooth right h).differentiableAt two_ne_zero).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_left y (pole right))
  have hh := (Certificate.Symbolic.chart_derivative i y).prodMk (hasFDerivAt_const (0:Plane) y)
  exact DFunLike.congr_fun (hd.unique (hh.congr_of_eventuallyEq
    (Eventually.of_forall (free_pole s right β E ε i)))) u

/-- No angular estimate uniform in the detuning is needed. -/
theorem free_injective (hε : ε ≠ 0) (h : Section.Valid s β E (params ε i (y,pole right))) :
    Function.Injective (fderiv ℝ (free s right β E ε i) (y,pole right)) := by
  let A := fderiv ℝ (free s right β E ε i) (y,pole right)
  have hzero (v : Phase) (hv : A v = 0) : v = 0 := by
    have h₁ : (A v).2 = 0 := congrArg Prod.snd hv
    rw [show (A v).2 = _ from free_second h v] at h₁
    have h₂ := column_kernel _ ((residual_wedge right ε (large_ne_zero h)).symm ▸ hε) h₁
    have h₃ : v.2 = 0 := norm_eq_zero.mp (by
      rw [← Increments.reflectVelocity_norm, h₂, norm_zero])
    rw [show v = (v.1,0) from Prod.ext rfl h₃] at hv
    have h₄ := (free_internal h v.1).symm.trans hv
    have h₅ : Certificate.Symbolic.frame i v.1 = 0 := congrArg Prod.fst h₄
    exact Prod.ext ((Certificate.Symbolic.frame i).injective (h₅.trans (map_zero _).symm)) h₃
  intro a b hab
  exact sub_eq_zero.mp (hzero _ (by rw [map_sub,show A a = A b from hab,sub_self]))


/-- The actual derivative from the coded coordinates to the free physical
pairs. The norm of its inverse may depend on ε. -/
def tangent (hε : ε ≠ 0) (h : Section.Valid s β E (params ε i (y,pole right))) :
    Phase ≃L[ℝ] Phase :=
  let D := fderiv ℝ (free s right β E ε i) (y,pole right)
  let hi : Function.Injective D := free_injective hε h
  (LinearEquiv.ofBijective D.toLinearMap
    ⟨hi, LinearMap.surjective_of_injective (f := D.toLinearMap) hi⟩).toContinuousLinearEquiv

theorem tangent_apply (hε : ε ≠ 0) (h : Section.Valid s β E (params ε i (y,pole right)))
    (v : Phase) : tangent hε h v = fderiv ℝ (free s right β E ε i) (y,pole right) v := rfl

theorem tangent_derivative (hε : ε ≠ 0) (h : Section.Valid s β E (params ε i (y,pole right))) :
    HasFDerivAt (free s right β E ε i) (tangent hε h).toContinuousLinearMap (y,pole right) :=
  ((free_smooth right h).differentiableAt two_ne_zero).hasFDerivAt


/-! ## Changing frames on a signed hit -/

/-- Conjugation when the chart at the destination may have a different
index from the chart at the source. -/
def rebase (J K : Phase ≃L[ℝ] Phase) (A : Matrix₄) : Matrix₄ :=
  K.toContinuousLinearMap ∘L (A ∘L J.symm.toContinuousLinearMap)

theorem rebase_apply (J K : Phase ≃L[ℝ] Phase) (A : Matrix₄) (v : Phase) :
    rebase J K A v = K (A (J.symm v)) := rfl

theorem rebase_on (J K : Phase ≃L[ℝ] Phase) (A : Matrix₄) (v : Phase) :
    rebase J K A (J v) = K (A v) := by rw [rebase_apply,J.symm_apply_apply]

private theorem inverse_chart {f : Phase → Phase} {x : Phase}
    {J : Phase ≃L[ℝ] Phase} (hf : ContDiffAt ℝ 2 f x)
    (hd : HasFDerivAt f J.toContinuousLinearMap x) :
    ∃ φ : Phase → Phase, ContDiffAt ℝ 2 φ (f x) ∧ φ (f x) = x ∧
      HasFDerivAt φ J.symm.toContinuousLinearMap (f x) ∧
      ∀ᶠ y in 𝓝 (f x), f (φ y) = y := by
  have hs := hf.hasStrictFDerivAt hd two_ne_zero
  exact ⟨hf.localInverse hd two_ne_zero, hf.to_localInverse hd two_ne_zero,
    hf.localInverse_apply_image hd two_ne_zero, hs.to_localInverse.hasFDerivAt,
    hs.eventually_right_inverse⟩

/-- Read both free pairs after a signed physical hit. Local smooth
inverses are taken only at the source point. -/
theorem rebase_blocks {χ ψ : Phase → Triple} {x : Phase} {p : Plane}
    {h e : Frequencies} {τ : Phase → ℝ} {F : Phase → Phase} {w : ℝ}
    {J K : Phase ≃L[ℝ] Phase}
    (hh : ∀ i, h i ≠ 0) (he : ∀ i, e i ^ 2 = 1)
    (hχ : ContDiffAt ℝ 2 χ x) (hτ : DifferentiableAt ℝ τ x)
    (hr : (read ∘ χ) x = (p,0)) (hJ : HasFDerivAt (read ∘ χ) J.toContinuousLinearMap x)
    (hK : HasFDerivAt (read ∘ ψ) K.toContinuousLinearMap (F x))
    (hF : DifferentiableAt ℝ F x)
    (hE : ∀ᶠ y in 𝓝 x, Modal.energy β (χ y) = E)
    (hi : (χ x).1 0 ≠ 0) (ho : (ψ (F x)).1 0 ≠ 0)
    (hm : ∀ y, sectionValue w (χ y) = 0)
    (hm' : ∀ y, sectionValue w (ψ y) = 0)
    (ha : hit β h e χ τ =ᶠ[𝓝 x] (ψ ∘ F)) :
    Blocks (rebase J K (fderiv ℝ F x)) := by
  have hs : ContDiffAt ℝ 2 (read ∘ χ) x := read.contDiff.contDiffAt.comp x hχ
  obtain ⟨φ, hc, hφ, hd, href⟩ := inverse_chart hs hJ
  rw [hr] at hc hφ hd href
  have ht : Tendsto φ (𝓝 (p,(0:Plane))) (𝓝 x) := hφ ▸ hd.continuousAt.tendsto
  have hs' : ContDiffAt ℝ 2 (χ ∘ φ) (p,(0:Plane)) :=
    (show ContDiffAt ℝ 2 χ (φ (p,0)) by rw [hφ]; exact hχ).comp _ hc
  have hτ' : DifferentiableAt ℝ (τ ∘ φ) (p,(0:Plane)) :=
    (show DifferentiableAt ℝ τ (φ (p,0)) by rw [hφ]; exact hτ).comp _ hd.differentiableAt
  have hi' : ((χ ∘ φ) (p,0)).1 0 ≠ 0 := by rw [Function.comp_apply,hφ]; exact hi
  have ho' : (hit β h e (χ ∘ φ) (τ ∘ φ) (p,0)).1 0 ≠ 0 := by
    change (hit β h e χ τ (φ (p,0))).1 0 ≠ 0
    rw [hφ,ha.eq_of_nhds]
    exact ho
  have hm'' : ∀ᶠ y in 𝓝 (p,(0:Plane)),
      sectionValue w (hit β h e (χ ∘ φ) (τ ∘ φ) y) = 0 := by
    filter_upwards [ht.eventually ha] with y hy
    change sectionValue w (hit β h e χ τ (φ y)) = 0
    rw [hy]
    exact hm' _
  have hB := physical_blocks hh he hs' hτ' (ht.eventually hE) href hi' ho'
    (Eventually.of_forall fun u => hm (φ u)) hm''
  have hg := hK.comp x hF.hasFDerivAt
  have hg' : HasFDerivAt ((read ∘ ψ) ∘ F)
      (K.toContinuousLinearMap ∘L fderiv ℝ F x) (φ (p,0)) := by rw [hφ]; exact hg
  have hu : HasFDerivAt (physical β h e (χ ∘ φ) (τ ∘ φ))
      (rebase J K (fderiv ℝ F x)) (p,0) := by
    apply (hg'.comp _ hd).congr_of_eventuallyEq
    filter_upwards [ht.eventually ha] with y hy
    exact congrArg read hy
  rw [hu.fderiv] at hB
  exact hB


end Kirchhoff.Slow.Endpoint
