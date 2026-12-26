module

public import Kirchhoff.Cascade.SharedBranch

@[expose] public section

/-!
# Dependence of a shared periodic mark on its supported frequencies

An orbit continued on its own support gives a family of periodic
points in every larger section. The new labels remain zero. The
construction works locally in the ambient parameters and the change
of time unit. Whenever the larger section also admits a unique
continuation through the chosen mark, these two continuations agree.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Modal.Mark

variable {ι κ : Type*} (j : ι ↪ κ)

/-- Settings seen by the periodic orbit, before embedding and dilation. -/
def activeSettings (a : ℝ) (u : Settings κ) : Settings ι :=
  (u.1, fun i => u.2 (j i) / a)

theorem activeSettings_match {a : ℝ} (ha : a ≠ 0)
    {s : Settings ι} {u : Settings κ}
    (h₁ : u.1 = s.1) (h₂ : ∀ i, u.2 (j i) = a * s.2 i) :
    activeSettings j a u = s := by
  apply Prod.ext h₁
  funext i
  change u.2 (j i) / a = s.2 i
  rw [h₂, mul_div_cancel_left₀ _ ha]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {r : ι} {b : Branch r r} {a : ℝ} {u : Settings κ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem contDiffAt_activeSettings (ha : a ≠ 0) (u : Settings κ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Settings κ => activeSettings j p.1 p.2) (a,u) := by
  refine ContDiffAt.prodMk contDiffAt_snd.fst (contDiffAt_pi.mpr ?_)
  intro i
  exact (contDiffAt_pi.mp contDiffAt_snd.snd (j i)).div contDiffAt_fst ha

namespace Branch.Family

variable (f : b.Family)

/-- The ambient initial point is computed solely in supported coordinates. -/
def extendedPoint (a : ℝ) (u : Settings κ) : Coords (j r) :=
  includeCoords j r (f.point (activeSettings j a u))

omit [Fintype κ] in
theorem extendedPoint_zero (a : ℝ) (u : Settings κ) {l : {l // l ≠ j r}}
    (hl : l.val ∉ range j) : f.extendedPoint j a u l = 0 :=
  includeCoords_zero j r _ hl

omit [Fintype κ] in
theorem extendedPoint_congr (a : ℝ) {u v : Settings κ}
    (h₁ : u.1 = v.1) (h₂ : ∀ i, u.2 (j i) = v.2 (j i)) :
    f.extendedPoint j a u = f.extendedPoint j a v := by
  have he : activeSettings j a u = activeSettings j a v :=
    Prod.ext h₁ (funext fun i => congrArg (· / a) (h₂ i))
  rw [extendedPoint, extendedPoint, he]

theorem contDiffAt_extendedPoint (ha : a ≠ 0) (hs : activeSettings j a u ∈ f.base) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Settings κ => f.extendedPoint j p.1 p.2) (a,u) :=
  (includeCoords j r).contDiff.contDiffAt.comp (a,u)
    ((f.contDiffAt_point hs).comp (a,u) (contDiffAt_activeSettings j ha u))

/-- Ambient settings and changes of time unit for which the selected
branch includes the extended point and the corresponding return time. -/
def compatible (c : Branch (j r) (j r)) : Set (ℝ × Settings κ) :=
  {p | p.1 ≠ 0 ∧ activeSettings j p.1 p.2 ∈ f.base ∧
    (p.2, f.extendedPoint j p.1 p.2) ∈ c.source ∧
    b.time (activeSettings j p.1 p.2, f.point (activeSettings j p.1 p.2)) / p.1 ∈ c.window}

theorem isOpen_compatible (c : Branch (j r) (j r)) : IsOpen (f.compatible j c) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨a,u⟩ ⟨ha,hs,hc,ht⟩
  have h₁ : ContinuousAt (fun z : ℝ × Settings κ => z.1) (a,u) := continuousAt_fst
  have h₂ := (contDiffAt_activeSettings j ha u).continuousAt
  have h₃ := continuousAt_snd.prodMk (f.contDiffAt_extendedPoint j ha hs).continuousAt
  have h₄ := ((f.contDiffAt_period hs).continuousAt.comp
    (f := fun z : ℝ × Settings κ => activeSettings j z.1 z.2) h₂).div h₁ ha
  exact (h₁.eventually_ne ha).and ((h₂.eventually (f.open_base.mem_nhds hs)).and
    ((h₃.eventually (c.isOpen_source.mem_nhds hc)).and
      (h₄.eventually (c.isOpen_window.mem_nhds ht))))

/-- A matching return exists for every spectator frequency vector.
Only the supported frequencies and the change of clock occur in the
hypotheses on the parameters. -/
theorem exists_compatible (ha : 0 < a) (hs : activeSettings j a u ∈ f.base)
    {W : Set ℝ}
    (hW : W ∈ 𝓝 (b.time (activeSettings j a u, f.point (activeSettings j a u)) / a)) :
    ∃ c : Branch (j r) (j r), (a,u) ∈ f.compatible j c ∧ c.window ⊆ W := by
  have hh : ∀ i, u.2 (j i) = a * (activeSettings j a u).2 i :=
    fun i => (mul_div_cancel₀ (u.2 (j i)) ha.ne').symm
  obtain ⟨c,hc,ht,hw⟩ := b.exists_extension j (f.source hs) hh ha hW
  exact ⟨c, ⟨ha.ne', hs, hc, ht ▸ c.time_mem _ hc⟩, hw⟩

variable {c : Branch (j r) (j r)}

theorem extendedPoint_fixed (hm : (a,u) ∈ f.compatible j c) :
    c.map (u, f.extendedPoint j a u) = f.extendedPoint j a u := by
  obtain ⟨ha,hs,hc,ht⟩ := hm
  have hh : ∀ i, u.2 (j i) = a * (activeSettings j a u).2 i :=
    fun i => (mul_div_cancel₀ (u.2 (j i)) ha).symm
  have he := b.map_extendParams j c (f.source hs) hh ha hc ht
  rw [f.fixed hs] at he
  exact he

theorem extendedPoint_time (hm : (a,u) ∈ f.compatible j c) :
    c.time (u, f.extendedPoint j a u) =
      b.time (activeSettings j a u, f.point (activeSettings j a u)) / a := by
  obtain ⟨ha,hs,hc,ht⟩ := hm
  have hh : ∀ i, u.2 (j i) = a * (activeSettings j a u).2 i :=
    fun i => (mul_div_cancel₀ (u.2 (j i)) ha).symm
  exact b.time_extendParams j c (f.source hs) hh ha hc ht

theorem extendedPoint_periodic (hm : (a,u) ∈ f.compatible j c) :
    let p : Params (j r) := (u, f.extendedPoint j a u)
    arc p (c.time p) = start p := by
  have he := c.start_advance hm.2.2.1
  rw [advance, f.extendedPoint_fixed j hm] at he
  exact he.symm

variable (g : c.Family)

/-- If the ambient point admits its own continuation, uniqueness on the
receiving patch identifies it with the zero extension. -/
theorem point_eq_extendedPoint (hm : (a,u) ∈ f.compatible j c)
    (hg : u ∈ g.base) (he : f.extendedPoint j a u ∈ g.patch) :
    g.point u = f.extendedPoint j a u :=
  (g.unique u hg _ he).mp (f.extendedPoint_fixed j hm)

theorem point_eq_extendedPoint_eventually (hm : (a,u) ∈ f.compatible j c)
    (hg : u ∈ g.base) (he : f.extendedPoint j a u ∈ g.patch) :
    ∀ᶠ z : ℝ × Settings κ in 𝓝 (a,u), z ∈ f.compatible j c ∧ z.2 ∈ g.base ∧
      g.point z.2 = f.extendedPoint j z.1 z.2 := by
  have hp := (f.contDiffAt_extendedPoint j hm.1 hm.2.1).continuousAt
  have h₂ : ContinuousAt (fun z : ℝ × Settings κ => z.2) (a,u) := continuousAt_snd
  filter_upwards [(f.isOpen_compatible j c).eventually_mem hm,
    h₂.eventually (g.open_base.mem_nhds hg), hp.eventually (g.open_patch.mem_nhds he)]
    with z hm' hg' he'
  exact ⟨hm', hg', f.point_eq_extendedPoint j g hm' hg' he'⟩

private theorem nearby_eq (hm : (a,u) ∈ f.compatible j c)
    (hg : u ∈ g.base) (he : f.extendedPoint j a u ∈ g.patch) :
    ∀ᶠ y in 𝓝 u, (a,y) ∈ f.compatible j c ∧ y ∈ g.base ∧
      g.point y = f.extendedPoint j a y := by
  have ht : Tendsto (fun y => (a,y)) (𝓝 u) (𝓝 (a,u)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ht.eventually (f.point_eq_extendedPoint_eventually j g hm hg he)

end Branch.Family

/-- Restriction of the full parameter variation to the supported one. -/
def selectSettings (a : ℝ) : Settings κ →L[ℝ] Settings ι :=
  LinearMap.toContinuousLinearMap {
    toFun := activeSettings j a
    map_add' := by
      intro x y
      refine Prod.ext rfl ?_
      funext i
      exact add_div _ _ _
    map_smul' := by
      intro d x
      refine Prod.ext rfl ?_
      funext i
      exact mul_div_assoc _ _ _ }

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem selectSettings_zero (a : ℝ) {v : Settings κ}
    (h₁ : v.1 = 0) (h₂ : ∀ i, v.2 (j i) = 0) : selectSettings j a v = 0 := by
  refine Prod.ext h₁ ?_
  funext i
  change v.2 (j i) / a = 0
  rw [h₂, zero_div]

namespace Branch.Family

variable {c : Branch (j r) (j r)} (f : b.Family) (g : c.Family)

/-- The differential on the larger parameter space factors through the
restriction to the supported settings. -/
theorem fderiv_point_extension (hm : (a,u) ∈ f.compatible j c)
    (hg : u ∈ g.base) (he : f.extendedPoint j a u ∈ g.patch) :
    fderiv ℝ g.point u = (includeCoords j r).comp
      ((fderiv ℝ f.point (activeSettings j a u)).comp (selectSettings j a)) := by
  have hd := (includeCoords j r).hasFDerivAt.comp u
    (((f.contDiffAt_point hm.2.1).differentiableAt (by simp)).hasFDerivAt.comp u
      (selectSettings j a).hasFDerivAt)
  exact (hd.congr_of_eventuallyEq
    ((f.nearby_eq j g hm hg he).mono fun _ h => h.2.2)).fderiv

theorem fderiv_point_spectators (hm : (a,u) ∈ f.compatible j c)
    (hg : u ∈ g.base) (he : f.extendedPoint j a u ∈ g.patch) {v : Settings κ}
    (h₁ : v.1 = 0) (h₂ : ∀ i, v.2 (j i) = 0) :
    fderiv ℝ g.point u v = 0 := by
  rw [f.fderiv_point_extension j g hm hg he, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, selectSettings_zero j a h₁ h₂, map_zero, map_zero]

/-- With the time unit fixed, the return duration also has zero
derivative in every purely spectator-frequency direction. -/
theorem fderiv_period_spectators (hm : (a,u) ∈ f.compatible j c)
    (hg : u ∈ g.base) (he : f.extendedPoint j a u ∈ g.patch) {v : Settings κ}
    (h₁ : v.1 = 0) (h₂ : ∀ i, v.2 (j i) = 0) :
    fderiv ℝ (fun y => c.time (y, g.point y)) u v = 0 := by
  have hd := (((f.contDiffAt_period hm.2.1).differentiableAt (by simp)).hasFDerivAt.comp u
    (selectSettings j a).hasFDerivAt).const_mul a⁻¹
  have hq : (fun y => c.time (y, g.point y)) =ᶠ[𝓝 u]
      (fun y => a⁻¹ * b.time (activeSettings j a y, f.point (activeSettings j a y))) := by
    filter_upwards [f.nearby_eq j g hm hg he] with y hy
    rw [hy.2.2, f.extendedPoint_time j hy.1, div_eq_mul_inv, mul_comm]
  rw [(hd.congr_of_eventuallyEq hq).fderiv]
  change a⁻¹ * fderiv ℝ _ _ (selectSettings j a v) = 0
  rw [selectSettings_zero j a h₁ h₂, map_zero, mul_zero]

/-- The nondegeneracy of the continued point follows from invertibility
of the displacement derivative on its patch. -/
theorem fixed_vector_zero {s : Settings ι} (hs : s ∈ f.base)
    (v : Coords r) (hv : fderiv ℝ (b.flight s) (f.point s) v = v) : v = 0 := by
  apply (f.invertible s hs _ (f.point_mem s hs)).injective
  rw [b.sectionDerivative_apply (f.source hs), hv, sub_self, map_zero]

theorem exists_compatible_closedBall (ha : 0 < a) (hs : activeSettings j a u ∈ f.base)
    {W : Set ℝ}
    (hW : W ∈ 𝓝 (b.time (activeSettings j a u, f.point (activeSettings j a u)) / a)) :
    ∃ c : Branch (j r) (j r), c.window ⊆ W ∧ ∃ δ > 0,
      Metric.closedBall (a,u) δ ⊆ f.compatible j c := by
  obtain ⟨c, hm, hw⟩ := f.exists_compatible j ha hs hW
  exact ⟨c, hw, Metric.nhds_basis_closedBall.mem_iff.mp
    ((f.isOpen_compatible j c).mem_nhds hm)⟩

open Cascade

/-- Nonresonance at the nominal supported orbit gives a unique ambient
continuation agreeing with the supported construction throughout a
compact neighbourhood. Only the nominal transverse traces are tested. -/
theorem exists_shared_family (ha : 0 < a) (hs : activeSettings j a u ∈ f.base)
    (hT : 0 ≤ b.time (activeSettings j a u, f.point (activeSettings j a u)))
    (hout : ∀ l ∉ range j,
      let s := activeSettings j a u
      let p : Params r := (s, f.point s)
      Hill.trace (Hill.profile s.1.1 s.2 (start p)) (b.time p) (u.2 l / a) ≠ 2)
    {W : Set ℝ}
    (hW : W ∈ 𝓝 (b.time (activeSettings j a u, f.point (activeSettings j a u)) / a)) :
    ∃ c : Branch (j r) (j r), c.window ⊆ W ∧ ∃ g : c.Family, ∃ δ > 0,
      ∀ z ∈ Metric.closedBall (a,u) δ, z ∈ f.compatible j c ∧ z.2 ∈ g.base ∧
        g.point z.2 = f.extendedPoint j z.1 z.2 := by
  obtain ⟨c,hm,hw⟩ := f.exists_compatible j ha hs hW
  have hh : ∀ i, u.2 (j i) = a * (activeSettings j a u).2 i :=
    fun i => (mul_div_cancel₀ (u.2 (j i)) ha.ne').symm
  obtain ⟨g,hg,he,_⟩ := b.exists_family_extendParams j c (f.source hs) hh ha.ne'
    hm.2.2.1 hm.2.2.2 (f.fixed hs) (f.fixed_vector_zero hs) hT hout
  exact ⟨c, hw, g, Metric.nhds_basis_closedBall.eventually_iff.mp
    (f.point_eq_extendedPoint_eventually j g hm hg he)⟩

end Branch.Family

end Kirchhoff.Modal.Mark
