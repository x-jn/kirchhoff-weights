module

public import Kirchhoff.Cascade.MarkedDiagonal
public import Kirchhoff.Cascade.MarkedFamily
public import Kirchhoff.Cascade.MarkedFrames

@[expose] public section

/-!
# Persistence of the period blocks at a marked join

The supported and ambient families agree on a neighbourhood in all
parameters. A strict trace test at the nominal mark persists on a
single closed ball, with the same labels for every component and
the same choice of full return.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Kirchhoff.Modal.Mark.Branch

open Hyperbolic Cascade

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {r : ι} {b : Branch r r}

private theorem trace_open {X : Type*} [TopologicalSpace X] {x : X}
    {U : X → Plane →L[ℝ] Plane} (hc : ContinuousAt U x) (ht : 2 < |tr (U x)|) :
    ∀ᶠ y in 𝓝 x, 2 < |tr (U y)| := by
  have hx := hc.clm_apply (continuousAt_const (y := e₁))
  have hy := hc.clm_apply (continuousAt_const (y := e₂))
  exact (hx.fst.add hy.snd).abs.tendsto.eventually_const_lt ht

omit [DecidableEq ι] in
private theorem transfer_continuousAt {X : Type*} [TopologicalSpace X]
    {β ρ t : X → ℝ} {h : X → ι → ℝ} {z : X → State ι} {x : X}
    (hβ : ContinuousAt β x) (hh : ContinuousAt h x) (hz : ContinuousAt z x)
    (hρ : ContinuousAt ρ x) (ht : ContinuousAt t x) :
    ContinuousAt (fun y => passiveTransfer (β y) (h y) (z y) (ρ y) (t y)) x := by
  let v := fun y => ((((β y, h y), z y), ρ y), t y)
  have hv : ContinuousAt v x := ((((hβ.prodMk hh).prodMk hz).prodMk hρ).prodMk ht)
  exact (contDiff_passiveTransfer_joint (ι := ι)).continuous.continuousAt.comp' (f := v) hv

namespace Family

variable (f : b.Family) (j : ι ↪ κ) {a : ℝ} {u : Settings κ}

/-- The unique free pair of a two-mode motion retains its saddle
structure near the nominal settings. -/
theorem eventually_internalBlock_saddle {s : Settings ι} (hs : s ∈ f.base)
    (hh : ∀ i, s.2 i ≠ 0) (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (hB : Saddle (b.internalBlock (s, f.point s) i)) :
    ∀ᶠ y in 𝓝 s, y ∈ f.base ∧ Saddle (b.internalBlock (y, f.point y) i) := by
  have hc : ContinuousAt (fun y => b.internalBlock (y, f.point y) i) s :=
    (b.continuousAt_internalBlock (f.source hs) i).comp_of_eq
      (continuousAt_id.prodMk (f.contDiffAt_point hs).continuousAt) rfl
  have htr := (b.internalBlock_area (f.source hs) hh i hi).trace_of_saddle hB
  have hn : ∀ᶠ y in 𝓝 s, ∀ k, y.2 k ≠ 0 := by
    apply eventually_all.mpr
    intro k
    exact (show ContinuousAt (fun y : Settings ι => y.2 k) s by fun_prop).eventually_ne (hh k)
  filter_upwards [f.open_base.mem_nhds hs, hn, trace_open hc htr] with y hy hyn hyt
  exact ⟨hy, (b.internalBlock_area (f.source hy) hyn i hi).saddle_of_trace hyt⟩

/-- Nominal settings, in the clock of the supported motion. -/
def supportedParams (z : ℝ × Settings κ) : Params r :=
  (activeSettings j z.1 z.2, f.point (activeSettings j z.1 z.2))

/-- The full list of pair operators at a continued marked point. -/
def familyBlock (i : {i // i ≠ r}) (z : ℝ × Settings κ) (l : {l // l ≠ j r}) :
    Plane →L[ℝ] Plane :=
  b.modalBlock j (f.supportedParams j z) z.2.2 z.1 i l

omit [DecidableEq κ] in
theorem continuousAt_supportedParams (ha : a ≠ 0) (hs : activeSettings j a u ∈ f.base) :
    ContinuousAt (f.supportedParams j) (a,u) := by
  have h := (contDiffAt_activeSettings j ha u).continuousAt
  exact h.prodMk ((f.contDiffAt_point hs).continuousAt.comp_of_eq h rfl)

theorem continuousAt_familyBlock (ha : a ≠ 0) (hs : activeSettings j a u ∈ f.base)
    (i : {i // i ≠ r}) (l : {l // l ≠ j r}) :
    ContinuousAt (fun z => f.familyBlock j i z l) (a,u) := by
  have hp := f.continuousAt_supportedParams j ha hs
  have hq : f.supportedParams j (a,u) ∈ b.source := f.source hs
  by_cases he : l = unmarkedEmbedding j r i
  · subst l
    simp only [familyBlock, modalBlock_internal]
    exact (b.continuousAt_internalBlock hq i).comp_of_eq hp rfl
  · simp only [familyBlock, modalBlock, ite_eq_right he]
    have hv := (contDiffAt_start (b.valid hq)).continuousAt.comp_of_eq hp rfl
    have ht := (b.contDiffAt_time hq).continuousAt.comp_of_eq hp rfl
    have hρ : ContinuousAt (fun z : ℝ × Settings κ => z.2.2 l.val / z.1) (a,u) :=
      (show ContinuousAt (fun z : ℝ × Settings κ => z.2.2 l.val) (a,u)
        by fun_prop).div continuousAt_fst ha
    exact transfer_continuousAt hp.fst.fst.fst hp.fst.snd hv hρ ht

theorem eventually_familyBlock (ha : 0 < a) (hs : activeSettings j a u ∈ f.base)
    (hh : ∀ k, (activeSettings j a u).2 k ≠ 0)
    (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (hB : ∀ l, MarkedFrames.Block (f.familyBlock j i (a,u) l)) :
    ∀ᶠ z in 𝓝 (a,u), 0 < z.1 ∧ activeSettings j z.1 z.2 ∈ f.base ∧
      ∀ l, MarkedFrames.Block (f.familyBlock j i z l) := by
  have h := (contDiffAt_activeSettings j ha.ne' u).continuousAt
  have h₁ : ∀ᶠ z in 𝓝 (a,u), 0 < z.1 :=
    continuousAt_fst.eventually (lt_mem_nhds ha)
  have h₂ : ∀ᶠ z in 𝓝 (a,u), ∀ k, (activeSettings j z.1 z.2).2 k ≠ 0 := by
    apply eventually_all.mpr
    intro k
    exact ((show Continuous (fun y : Settings ι => y.2 k) by fun_prop).continuousAt.comp_of_eq
      h rfl).eventually_ne (hh k)
  have h₃ : ∀ᶠ z in 𝓝 (a,u), ∀ l, 2 < |tr (f.familyBlock j i z l)| :=
    eventually_all.mpr fun l =>
      trace_open (f.continuousAt_familyBlock j ha.ne' hs i l) (hB l).2
  filter_upwards [h₁, h.eventually (f.open_base.mem_nhds hs), h₂, h₃] with z ha' hs' hh' ht'
  exact ⟨ha',hs',fun l =>
    ⟨b.modalBlock_area j (f.source hs') hh' z.2.2 z.1 i hi l, ht' l⟩⟩

variable {c : Branch (j r) (j r)} (g : c.Family)

theorem fderiv_familyBlock (hm : (a,u) ∈ f.compatible j c)
    (he : g.point u = f.extendedPoint j a u)
    (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (x : Coords (j r)) (l : {l // l ≠ j r}) :
    fderiv ℝ (c.flight u) (g.point u) x l = f.familyBlock j i (a,u) l (x l) := by
  have hh : ∀ k, u.2 (j k) = a * (activeSettings j a u).2 k :=
    fun k => (mul_div_cancel₀ (u.2 (j k)) hm.1).symm
  rw [he]
  exact b.fderiv_flight_modalBlock j c (f.source hm.2.1) hh hm.1 hm.2.2.1 hm.2.2.2 i hi x l

omit [Fintype κ] in
/-- The same supported mark and the same pair of active frequencies in
generation units give identical internal blocks on the two sides of
a join. There is no identification of the ambient spaces. -/
theorem familyBlock_join {τ : Type*} [DecidableEq τ] (k : ι ↪ τ)
    (i : {i // i ≠ r}) (z : ℝ × Settings κ) (w : ℝ × Settings τ)
    (h : activeSettings j z.1 z.2 = activeSettings k w.1 w.2) :
    f.familyBlock j i z (unmarkedEmbedding j r i) =
      f.familyBlock k i w (unmarkedEmbedding k r i) := by
  simp only [familyBlock, modalBlock_internal, supportedParams, h]

/-- Choose the ambient marked return and a positive radius simultaneously.
All frequencies of the enlarged system may vary independently within the
ball. The clock, the energy and the constant coefficient may also vary. -/
theorem exists_hyperbolic_family (ha : 0 < a) (hs : activeSettings j a u ∈ f.base)
    (hh : ∀ k, (activeSettings j a u).2 k ≠ 0)
    (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (hint : Saddle (b.internalBlock (f.supportedParams j (a,u)) i))
    (hT : 0 ≤ b.time (f.supportedParams j (a,u)))
    (hout : ∀ l ∉ range j, 2 < |Hill.trace
      (Hill.profile u.1.1 (activeSettings j a u).2 (start (f.supportedParams j (a,u))))
      (b.time (f.supportedParams j (a,u))) (u.2 l / a)|)
    {W : Set ℝ} (hW : W ∈ 𝓝 (b.time (f.supportedParams j (a,u)) / a)) :
    ∃ c : Branch (j r) (j r), c.window ⊆ W ∧ ∃ g : c.Family, ∃ δ > 0,
      ∀ z ∈ Metric.closedBall (a,u) δ, 0 < z.1 ∧ z ∈ f.compatible j c ∧ z.2 ∈ g.base ∧
        g.point z.2 = f.extendedPoint j z.1 z.2 ∧
        (∀ l, MarkedFrames.Block (f.familyBlock j i z l)) ∧
        (∀ x l, fderiv ℝ (c.flight z.2) (g.point z.2) x l =
          f.familyBlock j i z l (x l)) := by
  have hB : ∀ l, MarkedFrames.Block (f.familyBlock j i (a,u) l) :=
    b.modalBlock_hyperbolic j (f.source hs) hh i hi hint hT hout
  have htrace (l : κ) (hl : l ∉ range j) :
      Hill.trace (Hill.profile u.1.1 (activeSettings j a u).2 (start (f.supportedParams j (a,u))))
        (b.time (f.supportedParams j (a,u))) (u.2 l / a) ≠ 2 := by
    intro he
    have h := hout l hl
    rw [he] at h
    norm_num at h
  obtain ⟨c, hw, g, d, hd, hm⟩ := f.exists_shared_family j ha hs hT htrace hW
  refine ⟨c,hw,g,Metric.nhds_basis_closedBall.eventually_iff.mp ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (a,u) hd,
    f.eventually_familyBlock j ha hs hh i hi hB] with z hz hz'
  obtain ⟨h₁,h₂,h₃⟩ := hm z hz
  exact ⟨hz'.1,h₁,h₂,h₃,hz'.2.2,f.fderiv_familyBlock j g h₁ h₃ i hi⟩

end Family

end Kirchhoff.Modal.Mark.Branch
