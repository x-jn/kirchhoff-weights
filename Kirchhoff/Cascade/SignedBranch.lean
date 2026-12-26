module

public import Kirchhoff.Cascade.NormalBlock

@[expose] public section

/-!
# Sign lifts of physical section maps

A sign change is allowed to move the source set of a branch. Keeping the
same time window gives the physical event map in the reflected coordinates,
even when the original source and its reflection are disjoint.
-/

noncomputable section

namespace Kirchhoff.Modal.Mark

open Filter Set
open scoped Topology ContDiff

variable {ι : Type*} {r k : ι} {p : Params r} {e : ι → ℝ}

/-- In the section chart the same sign acts on both variables of
each retained pair. -/
def signedCoords (r : ι) (e : ι → ℝ) : Coords r →L[ℝ] Coords r where
  toFun x j := e j.val • x j
  map_add' x y := funext fun _ => smul_add _ _ _
  map_smul' c x := funext fun j => smul_comm (e j.val) c (x j)
  cont := by fun_prop

@[simp] theorem signedCoords_apply (x : Coords r) (j : {j // j ≠ r}) :
    signedCoords r e x j = e j.val • x j := rfl

theorem signedCoords_twice (he : ∀ j, e j ^ 2 = 1) (x : Coords r) :
    signedCoords r e (signedCoords r e x) = x := by
  funext j
  rw [signedCoords_apply, signedCoords_apply, smul_smul, ← sq, he, one_smul]

theorem signedParams_twice (he : ∀ j, e j ^ 2 = 1) (p : Params r) :
    signedParams r e (signedParams r e p) = p :=
  Prod.ext rfl (signedCoords_twice he p.2)

variable [Fintype ι] [DecidableEq ι]

theorem norm_signedCoords (he : ∀ j, e j ^ 2 = 1) (x : Coords r) :
    ‖signedCoords r e x‖ = ‖x‖ := by
  have h (y : Coords r) : ‖signedCoords r e y‖ ≤ ‖y‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    have hunit : ‖e j.val‖ = 1 := by
      rcases sq_eq_one_iff.mp (he j.val) with hp | hp <;> simp [hp]
    rw [signedCoords_apply, norm_smul, hunit, one_mul]
    exact norm_le_pi_norm y j
  exact le_antisymm (h x) (by simpa only [signedCoords_twice he] using h (signedCoords r e x))

theorem signed_admissible (h : p ∈ admissible r) (he : ∀ j, e j ^ 2 = 1)
    (hr : e r = 1) : signedParams r e p ∈ admissible r := by
  have h₀ : start p ∈ sectionSet p.1.1.1 p.1.1.2 r :=
    lift_mem_section (show p.2 ∈ domain p.1.1.1 p.1.1.2 r from h)
  have h₁ : reflectPairs e (start p) ∈ sectionSet p.1.1.1 p.1.1.2 r := by
    refine ⟨?_, ?_, (energy_reflect he _ _).trans h₀.2.2⟩
    · simp [reflectPairs, h₀.1]
    · simpa only [reflectPairs, hr, one_mul] using h₀.2.1
  rw [← start_signedParams h he hr] at h₁
  have h₂ := read_mem_domain h₁
  rw [start, read_lift] at h₂
  exact h₂

namespace Branch
variable (b : Branch r k) (he : ∀ j, e j ^ 2 = 1) (hr : e r = 1) (hk : e k = 1)

/-- Transport the entire branch, including its open source and its
positive-speed estimate. -/
def signed : Branch r k where
  source := signedParams r e ⁻¹' b.source
  window := b.window
  time := b.time ∘ signedParams r e
  speed := b.speed
  isOpen_source := b.isOpen_source.preimage (signedParams r e).continuous
  isOpen_window := b.isOpen_window
  valid := by
    intro q hq
    have hm := signed_admissible (b.valid (show signedParams r e q ∈ b.source from hq)) he hr
    rwa [signedParams_twice he] at hm
  freq q hq := b.freq (signedParams r e q) hq
  speed_pos := b.speed_pos
  speed_lt := by
    intro q hq s hs
    have hm := b.valid (show signedParams r e q ∈ b.source from hq)
    have hv := b.speed_lt _ hq s hs
    rw [← signedParams_twice he q, arc_signedParams hm he hr]
    simpa only [reflectPairs, hk, one_mul] using hv
  time_mem q hq := b.time_mem (signedParams r e q) hq
  unique := by
    intro q hq s hs
    have hm := b.valid (show signedParams r e q ∈ b.source from hq)
    have hc := b.unique _ hq s hs
    change (arc q s).1 k = 0 ↔ b.time (signedParams r e q) = s
    rw [← hc]
    rw [← signedParams_twice he q, arc_signedParams hm he hr, signedParams_twice he]
    simp only [reflectPairs, hk, one_mul, height]

theorem signed_mem :
    signedParams r e p ∈ (b.signed he hr hk).source ↔ p ∈ b.source := by
  change signedParams r e (signedParams r e p) ∈ b.source ↔ _
  rw [signedParams_twice he]

theorem signed_time (p : Params r) :
    (b.signed he hr hk).time (signedParams r e p) = b.time p :=
  congrArg b.time (signedParams_twice he p)

theorem signed_hit (hp : p ∈ b.source) :
    (b.signed he hr hk).hit (signedParams r e p) = reflectPairs e (b.hit p) := by
  rw [hit, signed_time, arc_signedParams (b.valid hp) he hr]
  rfl

theorem signed_map (hp : p ∈ b.source) :
    (b.signed he hr hk).map (signedParams r e p) = signedCoords k e (b.map p) := by
  rw [map, signed_hit b he hr hk hp]
  rfl

theorem signed_flight (hp : p ∈ b.source) :
    (b.signed he hr hk).flight p.1 (signedCoords r e p.2) =
      signedCoords k e (b.flight p.1 p.2) :=
  b.signed_map he hr hk hp

theorem fderiv_signed_time (hp : p ∈ b.source) (v : Params r) :
    fderiv ℝ (b.signed he hr hk).time (signedParams r e p) (signedParams r e v) =
      fderiv ℝ b.time p v := by
  have hm := (b.signed_mem he hr hk).mpr hp
  have h₁ := (((b.signed he hr hk).contDiffAt_time hm).differentiableAt
    (by simp)).hasFDerivAt.comp p (signedParams r e).hasFDerivAt
  have h₂ := ((b.contDiffAt_time hp).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique
    (h₂.congr_of_eventuallyEq (Eventually.of_forall (b.signed_time he hr hk)))) v

theorem fderiv_signed_map (hp : p ∈ b.source) (v : Params r) :
    fderiv ℝ (b.signed he hr hk).map (signedParams r e p) (signedParams r e v) =
      signedCoords k e (fderiv ℝ b.map p v) := by
  have hm := (b.signed_mem he hr hk).mpr hp
  have h₁ := (((b.signed he hr hk).contDiffAt_map hm).differentiableAt
    (by simp)).hasFDerivAt.comp p (signedParams r e).hasFDerivAt
  have h₂ := (signedCoords k e).hasFDerivAt.comp p
    ((b.contDiffAt_map hp).differentiableAt (by simp)).hasFDerivAt
  have h₃ : ((b.signed he hr hk).map ∘ signedParams r e) =ᶠ[𝓝 p] signedCoords k e ∘ b.map := by
    filter_upwards [b.isOpen_source.mem_nhds hp] with q hq using b.signed_map he hr hk hq
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq h₃)) v

theorem fderiv_signed_flight (hp : p ∈ b.source) (v : Coords r) :
    fderiv ℝ ((b.signed he hr hk).flight p.1) (signedCoords r e p.2) (signedCoords r e v) =
      signedCoords k e (fderiv ℝ (b.flight p.1) p.2 v) := by
  have hm := (b.signed_mem he hr hk).mpr hp
  exact ((b.signed he hr hk).fderiv_flight hm (signedCoords r e v)).trans
    ((b.fderiv_signed_map he hr hk hp (0,v)).trans
      (congrArg (signedCoords k e) (b.fderiv_flight hp v).symm))

end Branch

end Kirchhoff.Modal.Mark
