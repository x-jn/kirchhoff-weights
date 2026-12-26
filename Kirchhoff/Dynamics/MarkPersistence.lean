module

public import Kirchhoff.Dynamics.MarkReturn
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

/-!
# Persistence of a marked periodic point

The map in the implicit equation is the return in a fixed physical
time window on the actual energy section. Nondegeneracy means exactly
that the derivative at fixed parameters fixes no nonzero vector.
No assertion about the existence of a saddle is needed for the local
continuation argument.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Modal.Mark

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι}

/-- The parameters left free during continuation. -/
abbrev Settings (ι : Type*) := (ℝ × ℝ) × (ι → ℝ)

namespace Branch

variable (b : Branch r r) {p : Params r}

/-- Displacement of the section return. -/
def defect (p : Params r) : Coords r := b.map p - p.2

/-- Partial derivative of the displacement with respect to section coordinates. -/
def sectionDerivative (p : Params r) : Coords r →L[ℝ] Coords r :=
  fderiv ℝ b.defect p ∘L ContinuousLinearMap.inr ℝ (Settings ι) (Coords r)

theorem contDiffAt_defect (hp : p ∈ b.source) : ContDiffAt ℝ ∞ b.defect p :=
  (b.contDiffAt_map hp).sub contDiffAt_snd

theorem sectionDerivative_apply (hp : p ∈ b.source) (u : Coords r) :
    b.sectionDerivative p u = fderiv ℝ (b.flight p.1) p.2 u - u := by
  have hd := (b.contDiffAt_map hp).differentiableAt (by simp)
  have ht : fderiv ℝ b.defect p =
      fderiv ℝ b.map p - ContinuousLinearMap.snd ℝ (Settings ι) (Coords r) :=
    (hd.hasFDerivAt.sub hasFDerivAt_snd).fderiv
  rw [b.fderiv_flight hp, sectionDerivative, ht]
  rfl

theorem sectionDerivative_invertible (hp : p ∈ b.source)
    (hker : ∀ u, fderiv ℝ (b.flight p.1) p.2 u = u → u = 0) :
    (b.sectionDerivative p).IsInvertible := by
  have hi : Function.Injective (b.sectionDerivative p).toLinearMap := by
    intro u v huv
    have hzero : b.sectionDerivative p (u - v) = 0 :=
      (map_sub _ u v).trans (sub_eq_zero.mpr huv)
    rw [b.sectionDerivative_apply hp] at hzero
    exact sub_eq_zero.mp (hker _ (sub_eq_zero.mp hzero))
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, rfl⟩

theorem continuousAt_sectionDerivative (hp : p ∈ b.source) :
    ContinuousAt b.sectionDerivative p :=
  ((b.contDiffAt_defect hp).continuousAt_fderiv (by simp)).clm_comp continuousAt_const

/-- One continuation on an open parameter set, unique in an open
set of independent section coordinates. -/
structure Family where
  base : Set (Settings ι)
  patch : Set (Coords r)
  point : Settings ι → Coords r
  open_base : IsOpen base
  open_patch : IsOpen patch
  point_mem : ∀ a ∈ base, point a ∈ patch
  mem_source : ∀ a ∈ base, ∀ q ∈ patch, (a, q) ∈ b.source
  invertible : ∀ a ∈ base, ∀ q ∈ patch, (b.sectionDerivative (a, q)).IsInvertible
  unique : ∀ a ∈ base, ∀ q ∈ patch, b.map (a, q) = q ↔ point a = q

variable {b}

theorem Family.fixed (f : b.Family) {a : Settings ι} (ha : a ∈ f.base) :
    b.map (a, f.point a) = f.point a :=
  (f.unique _ ha _ (f.point_mem _ ha)).mpr rfl

theorem Family.source (f : b.Family) {a : Settings ι} (ha : a ∈ f.base) :
    (a, f.point a) ∈ b.source :=
  f.mem_source _ ha _ (f.point_mem _ ha)

theorem Family.contDiffAt_point (f : b.Family) {a : Settings ι} (ha : a ∈ f.base) :
    ContDiffAt ℝ ∞ f.point a := by
  have hD := b.contDiffAt_defect (f.source ha)
  have hi := f.invertible a ha _ (f.point_mem a ha)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hzero : b.defect (a, f.point a) = 0 := sub_eq_zero.mpr (f.fixed ha)
  have hs := hD.contDiffAt_implicitFunction hn hi
  have hτ := hD.implicitFunction_apply_self hn hi
  have hnear := hD.eventually_apply_implicitFunction hn hi
  rw [hzero] at hnear
  have hm : hD.implicitFunction hn hi a ∈ f.patch := hτ.symm ▸ f.point_mem a ha
  apply hs.congr_of_eventuallyEq
  filter_upwards [f.open_base.mem_nhds ha, hnear,
    hs.continuousAt.eventually (f.open_patch.mem_nhds hm)] with y hy he hy'
  exact (f.unique y hy _ hy').mp (sub_eq_zero.mp he)

theorem Family.contDiffOn_point (f : b.Family) :
    ContDiffOn ℝ ∞ f.point f.base := fun _ ha => (f.contDiffAt_point ha).contDiffWithinAt

theorem Family.periodic (f : b.Family) {a : Settings ι} (ha : a ∈ f.base) :
    arc (a, f.point a) (b.time (a, f.point a)) = start (a, f.point a) := by
  have h := b.start_advance (f.source ha)
  rw [advance, f.fixed ha] at h
  exact h.symm

theorem Family.contDiffAt_period (f : b.Family) {a : Settings ι} (ha : a ∈ f.base) :
    ContDiffAt ℝ ∞ (fun y => b.time (y, f.point y)) a :=
  (b.contDiffAt_time (f.source ha)).comp a (contDiffAt_id.prodMk (f.contDiffAt_point ha))

/-- Construct a unique smooth family near any nondegenerate marked point. -/
theorem exists_family (hp : p ∈ b.source) (hfix : b.map p = p.2)
    (hker : ∀ u, fderiv ℝ (b.flight p.1) p.2 u = u → u = 0) :
    ∃ f : b.Family, p.1 ∈ f.base ∧ p.2 ∈ f.patch ∧ f.point p.1 = p.2 := by
  have hd := b.contDiffAt_defect hp
  have hi := b.sectionDerivative_invertible hp hker
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hzero : b.defect p = 0 := sub_eq_zero.mpr hfix
  let τ := hd.implicitFunction hn hi
  have hτ : τ p.1 = p.2 := hd.implicitFunction_apply_self hn hi
  have hc : ContinuousAt τ p.1 := (hd.contDiffAt_implicitFunction hn hi).continuousAt
  have hu := hd.eventually_apply_eq_iff_implicitFunction hn hi
  rw [hzero] at hu
  have hnear : ∀ᶠ v in 𝓝 p, v ∈ b.source ∧ (b.sectionDerivative v).IsInvertible ∧
      (b.map v = v.2 ↔ τ v.1 = v.2) := by
    filter_upwards [b.isOpen_source.mem_nhds hp, hu,
      (b.continuousAt_sectionDerivative hp).eventually hi.eventually_nhds]
      with y hy he hiy
    exact ⟨hy, hiy, by simpa only [defect, sub_eq_zero] using he⟩
  obtain ⟨A, Q, hoA, hA, hoQ, hQ, hAQ⟩ := mem_nhds_prod_iff'.mp hnear
  have hmem : τ p.1 ∈ Q := by rw [hτ]; exact hQ
  have hgood : ∀ᶠ y in 𝓝 p.1, y ∈ A ∧ τ y ∈ Q :=
    (hoA.eventually_mem hA).and (hc.eventually (hoQ.eventually_mem hmem))
  obtain ⟨U, hU, hoU, hpU⟩ := mem_nhds_iff.mp hgood
  have hmem' (a : Settings ι) (ha : a ∈ U) (q : Coords r) (hq : q ∈ Q) :
      (a, q) ∈ b.source ∧ (b.sectionDerivative (a, q)).IsInvertible ∧
        (b.map (a, q) = q ↔ τ a = q) := hAQ (show (a, q) ∈ A ×ˢ Q from ⟨(hU ha).1, hq⟩)
  exact ⟨⟨U, Q, τ, hoU, hoQ, fun _ ha => (hU ha).2,
    fun _ ha _ hq => (hmem' _ ha _ hq).1,
    fun _ ha _ hq => (hmem' _ ha _ hq).2.1,
    fun _ ha _ hq => (hmem' _ ha _ hq).2.2⟩, hpU, hQ, hτ⟩

end Branch

end Kirchhoff.Modal.Mark
