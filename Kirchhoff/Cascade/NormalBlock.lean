module

public import Kirchhoff.Cascade.PassiveBridge
public import Kirchhoff.Dynamics.MarkReturn

@[expose] public section

/-!
# The external block of a marked return

At a zero outside mode the derivative of its outgoing pair is the passive
transfer applied to its incoming variation. Reflection of this mode fixes
the recovered positive velocity at the mark. It also fixes the time of the
selected crossing and every other outgoing pair, so the two mixed blocks
vanish. Both assertions hold for a flight between different marks.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Kirchhoff.Modal.Mark

open Cascade

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {r k i : ι} {p : Params r}

/-- The source chart records an entire pair at every non-omitted index. -/
theorem start_pair (p : Params r) (hir : i ≠ r) :
    ((start p).1 i, (start p).2 i) = p.2 ⟨i, hir⟩ :=
  congrFun (read_lift p.1.1.1 p.1.1.2 r p.2) ⟨i, hir⟩

namespace Branch

variable (b : Branch r k)

/-- The propagator is taken along the actual trajectory, including the
back reaction of a potentially nonzero outside pair. -/
def block (i : ι) (p : Params r) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  passiveTransfer p.1.1.1 p.1.2 (start p) (p.1.2 i) (b.time p)

theorem map_pair (p : Params r) (hir : i ≠ r) (hik : i ≠ k) :
    b.map p ⟨i, hik⟩ = b.block i p (p.2 ⟨i, hir⟩) := by
  rw [block, ← start_pair p hir, passiveTransfer_flow]
  rfl

theorem contDiffAt_block (hp : p ∈ b.source) (i : ι) :
    ContDiffAt ℝ ∞ (b.block i) p := by
  have hs := contDiffAt_start (b.valid hp)
  have hpar : ContDiffAt ℝ ∞ (fun y : Params r => (y.1.1.1, y.1.2)) p := by fun_prop
  have hf : ContDiffAt ℝ ∞ (fun y : Params r => y.1.2 i) p := by fun_prop
  let f := fun y : Params r => ((((y.1.1.1, y.1.2), start y), y.1.2 i), b.time y)
  have hfd : ContDiffAt ℝ ∞ f p := ((hpar.prodMk hs).prodMk hf).prodMk (b.contDiffAt_time hp)
  have hd := (contDiff_passiveTransfer_joint (ι := ι)).contDiffAt.comp p hfd
  exact hd

theorem map_pair_zero (hir : i ≠ r) (hik : i ≠ k) (hz : p.2 ⟨i, hir⟩ = 0) :
    b.map p ⟨i, hik⟩ = 0 := by
  rw [b.map_pair p hir hik, hz, map_zero]

/-- The first variation at a plane with zero outside pair. The operator
variation, including the change of hitting time, multiplies a zero vector. -/
theorem fderiv_map_pair (hp : p ∈ b.source) (hir : i ≠ r) (hik : i ≠ k)
    (hz : p.2 ⟨i, hir⟩ = 0) (d : Params r) :
    fderiv ℝ b.map p d ⟨i, hik⟩ = b.block i p (d.2 ⟨i, hir⟩) := by
  have h₁ := (hasFDerivAt_apply (𝕜 := ℝ) ⟨i, hik⟩ (b.map p)).comp p
    ((b.contDiffAt_map hp).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((b.contDiffAt_block hp i).differentiableAt (by simp)).hasFDerivAt.clm_apply
    ((hasFDerivAt_apply (𝕜 := ℝ) ⟨i, hir⟩ p.2).comp p hasFDerivAt_snd)
  have h := h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall fun y => b.map_pair y hir hik))
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Function.comp_apply, hz, map_zero, add_zero] using! DFunLike.congr_fun h d


/-- The external diagonal block of the fixed-setting return. -/
theorem fderiv_flight_pair (hp : p ∈ b.source) (hir : i ≠ r) (hik : i ≠ k)
    (hz : p.2 ⟨i, hir⟩ = 0) (v : Coords r) :
    fderiv ℝ (b.flight p.1) p.2 v ⟨i, hik⟩ = b.block i p (v ⟨i, hir⟩) := by
  rw [b.fderiv_flight hp, b.fderiv_map_pair hp hir hik hz]

theorem fderiv_flight_matrix (hp : p ∈ b.source) (hir : i ≠ r) (hik : i ≠ k)
    (hz : p.2 ⟨i, hir⟩ = 0) (ht : 0 ≤ b.time p) (v : Coords r) :
    Hill.vec (fderiv ℝ (b.flight p.1) p.2 v ⟨i, hik⟩) =
      (Hill.transfer (Hill.profile p.1.1.1 p.1.2 (start p)) (b.time p) (p.1.2 i)).mulVec
        (Hill.vec (v ⟨i, hir⟩)) := by
  rw [b.fderiv_flight_pair hp hir hik hz, block, Hill.transfer_as_matrix _ _ _ _ _ ht]

theorem block_det (i : ι) (p : Params r) :
    (b.block i p (1,0)).1 * (b.block i p (0,1)).2 -
    (b.block i p (1,0)).2 * (b.block i p (0,1)).1 = 1 :=
  passiveTransfer_det ..

end Branch

/-- Independent sign changes of the unmarked modal pairs. -/
def signedParams (r : ι) (e : ι → ℝ) : Params r →L[ℝ] Params r where
  toFun y := (y.1, fun j => e j.val • y.2 j)
  map_add' x y := by
    refine Prod.ext rfl ?_
    funext j
    exact smul_add _ _ _
  map_smul' c x := by
    refine Prod.ext rfl ?_
    funext j
    exact smul_comm (e j.val) c (x.2 j)
  cont := by fun_prop

variable {e : ι → ℝ}

theorem start_signedParams (hp : p ∈ admissible r) (he : ∀ j, e j ^ 2 = 1)
    (hr : e r = 1) :
    start (signedParams r e p) = reflectPairs e (start p) := by
  have hm : start p ∈ sectionSet p.1.1.1 p.1.1.2 r :=
    lift_mem_section (show p.2 ∈ domain p.1.1.1 p.1.1.2 r from hp)
  have hm' : reflectPairs e (start p) ∈ sectionSet p.1.1.1 p.1.1.2 r := by
    refine ⟨?_, ?_, (energy_reflect he _ _).trans hm.2.2⟩
    · simp [reflectPairs, hm.1]
    · simpa only [reflectPairs, hr, one_mul] using hm.2.1
  have heq : (signedParams r e p).2 = read r (reflectPairs e (start p)) := by
    funext j
    change e j.val • p.2 j = _
    rw [← show ((start p).1 j.val, (start p).2 j.val) = p.2 j from start_pair p j.property]
    rfl
  exact (congrArg (lift p.1.1.1 p.1.1.2 r) heq).trans (lift_read hm')

theorem arc_signedParams (hp : p ∈ admissible r) (he : ∀ j, e j ^ 2 = 1)
    (hr : e r = 1) (s : ℝ) :
    arc (signedParams r e p) s = reflectPairs e (arc p s) := by
  rw [arc, start_signedParams hp he hr, flow_reflect he]
  rfl


omit [Fintype ι] [DecidableEq ι] in
/-- A reflected direction cannot contribute to a locally invariant quantity. -/
private theorem fderiv_zero_of_reflection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Params r → F} {g' : Params r →L[ℝ] F} (hg : HasFDerivAt g g' p)
    {R : Params r →L[ℝ] Params r} {d : Params r} (hfix : R p = p) (hdir : R d = -d)
    (heq : ∀ᶠ y in 𝓝 p, g (R y) = g y) : g' d = 0 := by
  have hR : HasFDerivAt g g' (R p) := hfix.symm ▸ hg
  have h := (hR.comp p R.hasFDerivAt).unique (hg.congr_of_eventuallyEq heq)
  have hneg : -(g' d) = g' d := by
    simpa only [ContinuousLinearMap.comp_apply, hdir, map_neg] using DFunLike.congr_fun h d
  have hzero : (2 : ℝ) • g' d = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp hzero).resolve_left two_ne_zero

/-- Flip precisely the pair with label `i`. -/
def flipAt (i : ι) (j : ι) : ℝ := if j = i then -1 else 1

omit [Fintype ι] in
theorem flipAt_sq (i j : ι) : flipAt i j ^ 2 = 1 := by
  unfold flipAt
  split <;> norm_num

omit [Fintype ι] in
theorem flipAt_ne {j : ι} (h : i ≠ j) : flipAt i j = 1 :=
  ite_eq_right h.symm

omit [Fintype ι] in
theorem signedParams_fixed (hir : i ≠ r) (hz : p.2 ⟨i, hir⟩ = 0) :
    signedParams r (flipAt i) p = p := by
  refine Prod.ext rfl ?_
  funext j
  change flipAt i j.val • p.2 j = p.2 j
  by_cases h : i = j.val
  · have he : j = ⟨i, hir⟩ := Subtype.ext h.symm
    rw [he, hz, smul_zero]
  · rw [flipAt_ne h, one_smul]

omit [Fintype ι] in
theorem signedParams_single (hir : i ≠ r) (v : ℝ × ℝ) :
    signedParams r (flipAt i) (0, Pi.single ⟨i, hir⟩ v) = -(0, Pi.single ⟨i, hir⟩ v) := by
  refine Prod.ext ?_ ?_
  · exact (neg_zero).symm
  · funext j
    change flipAt i j.val • (Pi.single ⟨i, hir⟩ v : Coords r) j =
      -((Pi.single ⟨i, hir⟩ v : Coords r) j)
    by_cases h : j = ⟨i, hir⟩
    · subst j
      simp [flipAt]
    · simp [Pi.single_eq_of_ne h]

namespace Branch

variable (b : Branch r k)

theorem time_signedParams (hp : p ∈ b.source) (hps : signedParams r e p ∈ b.source)
    (he : ∀ j, e j ^ 2 = 1) (hr : e r = 1) :
    b.time (signedParams r e p) = b.time p := by
  apply (b.unique _ hps _ (b.time_mem p hp)).mp
  change (arc (signedParams r e p) (b.time p)).1 k = 0
  rw [arc_signedParams (b.valid hp) he hr]
  change e k * (arc p (b.time p)).1 k = 0
  exact mul_eq_zero_of_right _ (b.height_zero hp)

theorem hit_signedParams (hp : p ∈ b.source) (hps : signedParams r e p ∈ b.source)
    (he : ∀ j, e j ^ 2 = 1) (hr : e r = 1) :
    b.hit (signedParams r e p) = reflectPairs e (b.hit p) := by
  rw [hit, b.time_signedParams hp hps he hr, arc_signedParams (b.valid hp) he hr]
  rfl

theorem fderiv_time_single (hp : p ∈ b.source) (hir : i ≠ r)
    (hz : p.2 ⟨i, hir⟩ = 0) (v : ℝ × ℝ) :
    fderiv ℝ b.time p (0, Pi.single ⟨i, hir⟩ v) = 0 := by
  have hfix := signedParams_fixed hir hz
  refine fderiv_zero_of_reflection
    ((b.contDiffAt_time hp).differentiableAt (by simp)).hasFDerivAt hfix
    (signedParams_single hir v) ?_
  have hs : signedParams r (flipAt i) p ∈ b.source := hfix.symm ▸ hp
  filter_upwards [b.isOpen_source.mem_nhds hp,
    (signedParams r (flipAt i)).continuous.continuousAt.eventually
      (b.isOpen_source.mem_nhds hs)] with y hy hys
  exact b.time_signedParams hy hys (flipAt_sq i) (flipAt_ne hir)


/-- No unreflected output responds to a first-order normal variation. -/
theorem fderiv_map_single_ne (hp : p ∈ b.source) (hir : i ≠ r)
    (hz : p.2 ⟨i, hir⟩ = 0) (v : ℝ × ℝ) {j : {j // j ≠ k}} (hj : i ≠ j.val) :
    fderiv ℝ b.map p (0, Pi.single ⟨i, hir⟩ v) j = 0 := by
  have hfix := signedParams_fixed hir hz
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) j (b.map p)).comp p
    ((b.contDiffAt_map hp).differentiableAt (by simp)).hasFDerivAt
  refine fderiv_zero_of_reflection hd hfix (signedParams_single hir v) ?_
  have hs : signedParams r (flipAt i) p ∈ b.source := hfix.symm ▸ hp
  filter_upwards [b.isOpen_source.mem_nhds hp,
    (signedParams r (flipAt i)).continuous.continuousAt.eventually
      (b.isOpen_source.mem_nhds hs)] with y hy hys
  change read k (b.hit (signedParams r (flipAt i) y)) j = read k (b.hit y) j
  rw [b.hit_signedParams hy hys (flipAt_sq i) (flipAt_ne hir)]
  simp only [read, reflectPairs, flipAt_ne hj, one_mul]

/-- A pure external variation remains pure and propagates by the passive
transfer. This does not require either the flight or its receiving chart to
return to the same section. -/
theorem fderiv_flight_single (hp : p ∈ b.source) (hir : i ≠ r) (hik : i ≠ k)
    (hz : p.2 ⟨i, hir⟩ = 0) (v : ℝ × ℝ) :
    fderiv ℝ (b.flight p.1) p.2 (Pi.single ⟨i, hir⟩ v) =
      Pi.single ⟨i, hik⟩ (b.block i p v) := by
  funext j
  by_cases hj : j = ⟨i, hik⟩
  · subst j
    rw [b.fderiv_flight_pair hp hir hik hz, Pi.single_eq_same, Pi.single_eq_same]
  · rw [b.fderiv_flight hp, Pi.single_eq_of_ne hj]
    exact b.fderiv_map_single_ne hp hir hz v (fun h => hj (Subtype.ext h.symm))

end Branch

/-- At each time the coefficient has zero first variation in a pure
external direction. This includes the initial positive root correction. -/
theorem fderiv_coeff_single (hp : p ∈ admissible r) (hir : i ≠ r)
    (hz : p.2 ⟨i, hir⟩ = 0) (v : ℝ × ℝ) (s : ℝ) :
    fderiv ℝ (fun y => coeff p.1.1.1 (arc y s)) p (0, Pi.single ⟨i, hir⟩ v) = 0 := by
  have hfix := signedParams_fixed hir hz
  have ha : ContDiffAt ℝ ∞ (fun y : Params r => arc y s) p :=
    (contDiffAt_arc hp s).comp p (contDiffAt_id.prodMk (contDiffAt_const (c := s)))
  have hd := (contDiff_coeff p.1.1.1 ∞).contDiffAt.comp p ha
  refine fderiv_zero_of_reflection (hd.differentiableAt (by simp)).hasFDerivAt hfix
    (signedParams_single hir v) ?_
  filter_upwards [(isOpen_admissible r).mem_nhds hp] with y hy
  change coeff _ (arc _ _) = coeff _ (arc _ _)
  rw [arc_signedParams hy (flipAt_sq i) (flipAt_ne hir), coeff_reflect (flipAt_sq i)]

end Kirchhoff.Modal.Mark
