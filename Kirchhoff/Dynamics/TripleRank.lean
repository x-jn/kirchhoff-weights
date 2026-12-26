module

public import Kirchhoff.Dynamics.SignedGerms
public import Kirchhoff.Slow.Flight

@[expose] public section

/-!
# Transversality of the signed physical three-mode section

The large and small axes give an invertible differential at fixed nonzero
detuning. In the rotating coordinates, reading the low velocity and the
four free section coordinates separates the field from all chart tangents.
This rank test survives both the ordering and the signs of the three pairs.
-/

noncomputable section

namespace Kirchhoff.TripleRank

open Slow Filter Set SignedGerms
open Slow.PhysicalLift (Order Triple pack packMap frequencies)
open Slow.Rotation (State lift gap field physical)
open Slow.Section (Side)
open RawOrbit (Space)
open scoped ContDiff Topology

/-- A positive regular branch of the energy equation with a transverse flight. -/
structure Regular (s : Side) (β E h g δ ε : ℝ) (z : Space) : Prop where
  valid : Section.Valid s β E (ε,z)
  transverse : (Section.lowPair s (field β h g δ ε (Section.embed s β E (ε,z)))).2 ≠ 0

variable {s : Side} {β E h g δ ε : ℝ} {z : Space} {w : State} {e : Fin 3 → ℝ}

private theorem nonzero (hw : 0 < gap ε w) : Coordinates.sq w.1.1 ≠ 0 :=
  ((Coordinates.sq_nonneg _).trans_lt (sub_pos.mp hw)).ne'

theorem smooth_lift (hw : 0 < gap ε w) : ContDiffAt ℝ ∞ (lift ε) w :=
  ((Coordinates.contDiffAt_chart (ε := ε) (z := w.1) (nonzero hw)).comp w
    contDiffAt_fst).prodMk contDiffAt_snd

theorem injective_lift (hε : ε ≠ 0) (hw : 0 < gap ε w) :
    Function.Injective (fderiv ℝ (lift ε) w) := by
  have hh := (Coordinates.contDiffAt_chart (ε := ε) (z := w.1)
    (nonzero hw)).differentiableAt (by simp)
  have hd := (hh.hasFDerivAt.comp w hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hi := (Coordinates.fderiv_recover_chart hε
    (Coordinates.mem_source (z := w.1) (ε := ε) (sub_pos.mp hw))).injective
  intro u v huv
  rw [show fderiv ℝ (lift ε) w = _ from hd.fderiv] at huv
  have h₁ := congrArg Prod.fst huv
  have h₂ := congrArg Prod.snd huv
  exact Prod.ext (hi h₁) h₂

theorem lift_field (β h g δ : ℝ) (hw : 0 < gap ε w) :
    fderiv ℝ (lift ε) w (field β h g δ ε w) = physical β h g δ ε (lift ε w) := by
  let v := field β h g δ ε w
  let c (u : ℝ) := w + u • v
  have hc : c 0 = w := by simp [c]
  have hd : HasDerivAt c v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w
  have h₀ : HasDerivAt c (field β h g δ ε (c 0)) 0 := by rwa [hc]
  have hg : 0 < gap ε (c 0) := by rwa [hc]
  have hl := Rotation.pushforward h₀ (nonzero hg) hg.ne'
  have hd' := ((smooth_lift hg).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [hc] using hd'.unique hl

/-- The velocity defining the section followed by its four free coordinates. -/
private def read (s : Side) : State →L[ℝ] ℝ × Space :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => ((Section.lowPair s w).2, Section.highPair s w, w.1.2)
    map_add' := by intro u v; cases s <;> rfl
    map_smul' := by intro a u; cases s <;> rfl
  }

private def entry (s : Side) (β E ε : ℝ) (z : Space) :=
  Section.embed s β E (ε,z)

private theorem smooth_entry (hz : Section.Valid s β E (ε,z)) :
    ContDiffAt ℝ ∞ (entry s β E ε) z :=
  (hz.smooth.of_le le_top).comp (f := fun y => (ε,y)) z
    (contDiffAt_const.prodMk contDiffAt_id)

private theorem read_deriv (hz : Section.Valid s β E (ε,z)) (v : Space) :
    read s (fderiv ℝ (entry s β E ε) z v) = (0,v) := by
  have he : read s ∘ entry s β E ε = fun y => ((0 : ℝ),y) := by
    funext y
    change ((Section.lowPair s (entry s β E ε y)).2,
      Section.highPair s (entry s β E ε y), (entry s β E ε y).1.2) = _
    simp only [entry, Section.embed, Section.lowPair_state, Section.highPair_state,
      Section.slow_state, Prod.mk.eta]
  have hd := (read s).hasFDerivAt.comp z
    ((smooth_entry hz).differentiableAt (by simp)).hasFDerivAt
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_prodMk_right 0 z)) v

private def reflect (e : Fin 3 → ℝ) : Triple →L[ℝ] Triple :=
  LinearMap.toContinuousLinearMap {
    toFun := Modal.reflectPairs e
    map_add' := by intro u v; ext i <;> simp [Modal.reflectPairs, mul_add]
    map_smul' := by
      intro a u
      ext i <;> simp [Modal.reflectPairs, mul_left_comm]
  }

private def signedPack (σ : Order) (e : Fin 3 → ℝ) : State →L[ℝ] Triple :=
  (reflect e).comp (packMap σ)

private theorem signedPack_injective (σ : Order) (he : ∀ j, e j ^ 2 = 1) :
    Function.Injective (signedPack σ e) := by
  have hi : Function.LeftInverse (Modal.reflectPairs e) (Modal.reflectPairs e) :=
    Modal.reflect_involution he
  exact hi.injective.comp (PhysicalLift.pack_injective σ)

private theorem signedPack_field (σ : Order) (he : ∀ j, e j ^ 2 = 1)
    (β h g δ ε : ℝ) (w : State) :
    signedPack σ e (physical β h g δ ε w) =
      Modal.field β (frequencies σ h g δ ε) (signedPack σ e w) := by
  change Modal.reflectPairs e (pack σ (physical β h g δ ε w)) =
    Modal.field β _ (Modal.reflectPairs e (pack σ w))
  rw [PhysicalLift.field_pack, Modal.field_reflect he]

theorem smooth (σ : Order) (e : Fin 3 → ℝ) (hz : Regular s β E h g δ ε z) :
    ContDiffAt ℝ ∞ (X σ s β E ε e) z :=
  (signedPack σ e).contDiff.contDiffAt.comp z
    ((smooth_lift hz.valid.separated).comp (f := entry s β E ε) z (smooth_entry hz.valid))

theorem rank (σ : Order) (he : ∀ j, e j ^ 2 = 1) (hε : ε ≠ 0)
    (hz : Regular s β E h g δ ε z) (v : Space) (t : ℝ)
    (hv : fderiv ℝ (X σ s β E ε e) z v =
      t • Modal.field β (frequencies σ h g δ ε) (X σ s β E ε e z)) : v = 0 := by
  let w := entry s β E ε z
  have hw : 0 < gap ε w := hz.valid.separated
  have h₁ := ((smooth_entry hz.valid).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((smooth_lift hw).differentiableAt (by simp)).hasFDerivAt
  have h₃ := (signedPack σ e).hasFDerivAt.comp z (h₂.comp z h₁)
  rw [show fderiv ℝ (X σ s β E ε e) z = _ from h₃.fderiv] at hv
  have h₄ : fderiv ℝ (entry s β E ε) z v = t • field β h g δ ε w := by
    apply injective_lift hε hw
    apply signedPack_injective σ he
    rw [map_smul, lift_field β h g δ hw, map_smul, signedPack_field σ he]
    exact hv
  have h₅ := read_deriv hz.valid v
  rw [h₄, map_smul] at h₅
  have h₆ := congrArg Prod.fst h₅
  change t * (Section.lowPair s (field β h g δ ε w)).2 = 0 at h₆
  have ht := (mul_eq_zero.mp h₆).resolve_right hz.transverse
  rw [ht, zero_smul] at h₅
  exact (congrArg Prod.snd h₅).symm

/-- On the positive branch the defining root supplies the same energy
even at nearby section points. -/
theorem energy (σ : Order) (he : ∀ j, e j ^ 2 = 1) (hz : Regular s β E h g δ ε z) :
    ∀ᶠ y in 𝓝 z, Modal.energy β (X σ s β E ε e y) = E := by
  have hc : ContinuousAt (fun y : Space => Section.root s β E (ε,y)) z := by
    have hu : Continuous (fun w : State => (Section.lowPair s w).1) := by
      cases s <;> simp only [Section.lowPair] <;> fun_prop
    simpa only [Function.comp_def, entry, Section.embed, Section.lowPair_state] using
      hu.continuousAt.comp (smooth_entry hz.valid).continuousAt
  filter_upwards [continuousAt_const.eventually_lt hc hz.valid.positive] with y hy
  rw [X, Modal.energy_reflect he, PhysicalLift.energy_pack]
  change Section.energy s β (ε,y) (Section.root s β E (ε,y)) = E
  change 0 < Section.root s β E (ε,y) at hy
  unfold Section.root at hy ⊢
  split
  · next h => exact h.choose_spec.2
  · next h => rw [dite_eq_right h] at hy; exact (lt_irrefl _ hy).elim

theorem regular_near (s : Side) (δ : ℝ) (hβ : 0 < β) (hh : 0 < h) (hg : 0 < g)
    (hx : 0 < Section.position β E z.1) (hy : 0 < Coordinates.sq z.1) :
    ∀ᶠ u : ℝ × Space in 𝓝 (0,z), Regular s β E h g δ u.1 u.2 := by
  have h₀ := Section.valid_near s (z := z) hβ hx hy
  have hv := h₀.self_of_nhds
  let V (u : ℝ × Space) := field β h g δ u.1 (Section.embed s β E u)
  have hs : ContDiffAt ℝ ∞ V (0,z) :=
    Rotation.smooth_field contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
      contDiffAt_fst (hv.smooth.of_le le_top) (nonzero hv.separated) hv.separated.ne'
  have hc : ContinuousAt (fun u => (Section.lowPair s (V u)).2) (0,z) := by
    cases s
    · exact hs.continuousAt.fst.fst.snd
    · exact hs.continuousAt.snd.snd
  have hn : (Section.lowPair s (V (0,z))).2 ≠ 0 := by
    dsimp only [V]
    rw [Rotation.field_zero, Section.embed_zero s hβ hx]
    cases s <;>
      simp only [Section.state, Section.lowPair, Rotation.planar, Rotation.osc,
        Rotation.base]
    · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hh.ne') (by positivity)) hx.ne'
    · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hg.ne') (by positivity)) hx.ne'
  exact (h₀.and (hc.eventually_ne hn)).mono (fun _ hu => ⟨hu.1, hu.2⟩)

/-- A single transverse neighbourhood covers every point of a compact section family. -/
theorem regular_compact (s : Side) (δ : ℝ) (hβ : 0 < β) (hh : 0 < h) (hg : 0 < g)
    {K : Set Space} (hK : IsCompact K) (hx : ∀ z ∈ K, 0 < Section.position β E z.1)
    (hy : ∀ z ∈ K, 0 < Coordinates.sq z.1) :
    ∃ r > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ r → ∀ z ∈ K, Regular s β E h g δ ε z := by
  let U := {u : ℝ × Space | Regular s β E h g δ u.1 u.2}
  obtain ⟨r, hr, hu⟩ := Rotation.compact_tube (U := interior U) hK isOpen_interior
    (fun z hz => mem_interior_iff_mem_nhds.mpr (regular_near s δ hβ hh hg (hx z hz) (hy z hz)))
  exact ⟨r, hr, fun ε hε z hz => interior_subset (hu (a := (ε,z)) ⟨abs_le.mp hε, hz⟩)⟩

open Certificate.Physical (allBoxes)

abbrev AtHit (s : Side) (δ ε : ℝ) (z : Space) :=
  Regular s Flight.β Flight.level (Flight.ν s) (Flight.μ s) δ ε z

/-- One radius works for frequency detuning and displacement of the fast
point from the whole certified table. The slow variables have a fixed bound. -/
theorem regular_tube (s : Side) (δ B : ℝ) :
    ∃ r > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ r → ∀ z : Space,
      (∃ a ∈ allBoxes, ‖z.1 - a‖ ≤ r) → ‖z.2‖ ≤ B → AtHit s δ ε z := by
  have hh : 0 < Flight.ν s := by
    cases s <;> norm_num [Flight.ν, PlanarArc.index, Certificate.Physical.frequencies]
  have hg : 0 < Flight.μ s := by
    cases s <;>
      norm_num [Flight.μ, PlanarArc.index, PlanarArc.other, Certificate.Physical.frequencies]
  let K : Set (ℝ × Space) :=
    {(0 : ℝ)} ×ˢ (allBoxes ×ˢ Metric.closedBall (0 : Coordinates.Pair) B)
  have hK : IsCompact K := isCompact_singleton.prod
    (Certificate.Physical.compact_allBoxes.prod (isCompact_closedBall _ _))
  let U := {u : ℝ × Space | AtHit s δ u.1 u.2}
  have hu : K ⊆ interior U := by
    rintro ⟨ε, a, η⟩ ⟨he, ha, _⟩
    change ε = 0 at he
    subst ε
    obtain ⟨_, hb⟩ := Certificate.Physical.mem_allBoxes.mp ha
    exact mem_interior_iff_mem_nhds.mpr
      (regular_near s δ (z := (a,η)) (by norm_num [Flight.β]) hh hg
        (by rw [Section.position_fixed]; exact hb.x_pos)
        ((by norm_num : (0 : ℝ) < (1/10) ^ 2).trans hb.high_pair))
  obtain ⟨r, hr, hs⟩ := hK.exists_cthickening_subset_open isOpen_interior hu
  refine ⟨r, hr, ?_⟩
  rintro ε hε z ⟨a, ha, hd⟩ hη
  have hm : ((0 : ℝ), a, z.2) ∈ K := ⟨rfl, ha, by simpa using hη⟩
  have hd' : (ε,z) ∈ Metric.closedBall ((0 : ℝ), a, z.2) r := by
    rw [mem_closedBall_iff_norm, Prod.norm_def]
    apply max_le
    · simpa only [Prod.fst_sub, sub_zero, Real.norm_eq_abs] using hε
    · rw [Prod.norm_def]
      exact max_le hd (by simpa using hr.le)
  exact interior_subset (hs (Metric.closedBall_subset_cthickening hm r hd'))

theorem regular_boxes (s : Side) (δ B : ℝ) :
    ∃ r > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ r → ∀ z : Space,
      z.1 ∈ allBoxes → ‖z.2‖ ≤ B → AtHit s δ ε z := by
  obtain ⟨r, hr, h⟩ := regular_tube s δ B
  exact ⟨r, hr, fun ε hε z hz => h ε hε z ⟨z.1, hz, by simpa using hr.le⟩⟩

/-- At each signed hit the section satisfies the full rank test needed
for sampling after an arbitrary transport by the physical flow. -/
theorem AtHit.sampling (σ : Order) (l : ℤ → Itinerary.Node) (n : ℤ)
    (hε : ε ≠ 0) (hz : AtHit s δ ε z) :
    ContDiffAt ℝ ∞ (chart σ s ε l n) z ∧
    (∀ᶠ y in 𝓝 z, Modal.energy Flight.β (chart σ s ε l n y) = Flight.level) ∧
    ∀ v : Space, ∀ t : ℝ, fderiv ℝ (chart σ s ε l n) z v =
      t • Modal.field Flight.β (freq σ s δ ε) (chart σ s ε l n z) → v = 0 :=
  ⟨smooth σ _ hz, energy σ (TripleFlight.orientation_sq σ s l n) hz,
    rank σ (TripleFlight.orientation_sq σ s l n) hε hz⟩

open Increments (unphase)
open Itinerary (Node)
open Metric

theorem atHit_of_landing {i : Node} (h : Flight.Landing s δ i (ε,z)) :
    AtHit s δ ε z := ⟨h.valid, h.startNeg.ne⟩

set_option maxRecDepth 4096 in
/-- In frame coordinates the enlarged balls can be chosen before the
itineraries and include the whole support of both cutoffs. -/
theorem regular_frames (s : Side) (δ B : ℝ) {R : ℝ}
    (hR : ∀ i : Node, ∀ w : Coordinates.Pair, ‖w‖ ≤ R →
      Certificate.Symbolic.chart i w ∈ Certificate.Physical.domain ∧
        0 < Coordinates.sq (Certificate.Symbolic.chart i w)) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ i : Node, ∀ w η : Coordinates.Pair, ‖w‖ ≤ R → ‖η‖ ≤ B →
      AtHit s δ ε (Certificate.Symbolic.chart i w, unphase η) := by
  let K := closedBall (0 : Coordinates.Pair) R ×ˢ closedBall (0 : Coordinates.Pair) B
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  apply eventually_all.mpr
  intro i
  let A (y : ℝ × Space) := (y.1, Certificate.Symbolic.chart i y.2.1, unphase y.2.2)
  have hc : Continuous A := continuous_fst.prodMk
    (((FastFlight.chart_smooth i).continuous.comp continuous_snd.fst).prodMk
      ((Increments.reflectVelocity.continuous.add continuous_const).comp continuous_snd.snd))
  have h : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ K,
      AtHit s δ ε (Certificate.Symbolic.chart i x.1, unphase x.2) := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨hx', hq⟩ := hR i x.1 (by simpa [mem_closedBall] using hx.1)
    have hu := Flight.landing_near s δ i hx' hq (unphase x.2)
    filter_upwards [(hc.continuousAt (x := (0,x))).eventually hu] with y hy
    exact atHit_of_landing (i := i) hy
  filter_upwards [h] with ε hε w η hw hη
  exact hε (w,η) ⟨by simpa [mem_closedBall] using hw, by simpa [mem_closedBall] using hη⟩

set_option maxRecDepth 4096 in
/-- The detuning cutoff is common to every two-sided code and every matched
trajectory in the inner region, including both periodic tails. -/
theorem regular_trajectory (s : Side) (δ : ℝ) (c : ContDiffBump (0 : ℝ)) :
    ∃ R > Certificate.Section.radius, ∀ᶠ ε : ℝ in 𝓝 0,
      ∀ (f : ContDiffBump (0 : ℝ)), f.rIn ≤ R →
      ∀ (S : Matching.System Coordinates.Pair Coordinates.Pair) (p : ℤ → Node)
        (a : ℤ → Coordinates.Pair) (x : Matching.Pair Coordinates.Pair Coordinates.Pair),
        RawOrbit.Inside S a c f ε x →
        ∀ n, AtHit s δ ε (RawOrbit.trajectory S p a ε x n) := by
  obtain ⟨R, hr, hR⟩ := FastFlight.enlargement
  refine ⟨R, hr, ?_⟩
  filter_upwards [regular_frames s δ c.rIn hR] with ε hε f hf S p a x hx n
  exact hε (p n) (x.1 n + a n) (S.slowAt ε x n) ((hx n).1.le.trans hf) (hx n).2.le

end Kirchhoff.TripleRank
