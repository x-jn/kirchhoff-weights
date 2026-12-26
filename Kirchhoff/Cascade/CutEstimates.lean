module

public import Kirchhoff.Cascade.CutWindows
public import Kirchhoff.Cascade.ReturnStops

@[expose] public section

/-!
# Uniform derivatives on marked cuts

The branch and its duration use the same parameters and prescribed
crossing. Each retained mode is transported along that branch by the
linear transfer in the physical phase coordinates. All derivatives below
are taken in the section variable with the active parameters held fixed.
-/

noncomputable section

open Set Filter Metric BoundedContinuousFunction
open scoped Topology ContDiff

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark ReturnResidual

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
  {b : Cut r k} {p : Base ι} {x : ℤ →ᵇ Coords r}
  {C R : ℝ}

/-- Pointwise bounds for use in all three flight types. -/
structure RegularAt (b : Branch r k) (a : Parameters ι) (z : Coords r) (C : ℝ) : Prop where
  source : (a,z) ∈ b.source
  flight_first : ‖fderiv ℝ (b.flight a) z‖ ≤ C
  flight_second : Residual.secondNorm (b.flight a) z ≤ C
  time_first : ‖fderiv ℝ (fun y => b.time (a,y)) z‖ ≤ C
  time_second : Residual.secondNorm (fun y => b.time (a,y)) z ≤ C
  matrix_first : ∀ i, ‖fderiv ℝ (idealMatrix b a i) z‖ ≤ C
  matrix_second : ∀ i, Residual.secondNorm (idealMatrix b a i) z ≤ C

theorem RegularAt.mono {a : Branch r k} {z : Coords r} {C' : ℝ}
    (h : RegularAt a p z C) (hC : C ≤ C') : RegularAt a p z C' :=
  ⟨h.source, h.flight_first.trans hC, h.flight_second.trans hC, h.time_first.trans hC,
    h.time_second.trans hC, fun i => (h.matrix_first i).trans hC,
    fun i => (h.matrix_second i).trans hC⟩

set_option maxHeartbeats 700000 in
/-- Joint smoothness also controls variations of the parameters along a
compact family of cuts. -/
theorem smooth_transfer {a : Branch r k} {w : Params r} (hw : w ∈ a.source)
    (i : Axis r) :
    ContDiffAt ℝ ∞ (fun z : Params r => idealMatrix a z.1 i z.2) w := by
  have h₁ : ContDiffAt ℝ ∞ (fun z : Params r => (z.1.1.1,z.1.2)) w :=
    contDiffAt_fst.fst.fst.prodMk contDiffAt_fst.snd
  have h₂ : ContDiffAt ℝ ∞ (fun z : Params r => z.1.2 i.val) w :=
    contDiffAt_pi.mp contDiffAt_fst.snd i.val
  exact (contDiff_passiveTransfer_joint (ι := ι)).contDiffAt.comp (f := fun z : Params r =>
      ((((z.1.1.1,z.1.2),start z),z.1.2 i.val),a.time z)) w
    (((h₁.prodMk (contDiffAt_start (a.valid hw))).prodMk h₂).prodMk (a.contDiffAt_time hw))

section Bounds

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Simultaneous size and Lipschitz bounds for a function and its first
two section derivatives on a closed neighbourhood. -/
structure Derivatives (K : Set (Params r)) (R C : ℝ) (f : Base ι → Coords r → Y) : Prop where
  value : ParameterBounds.Bound K R C (Function.uncurry f)
  first : ParameterBounds.Bound K R C (Function.uncurry (ParameterBounds.D f))
  second : ParameterBounds.Bound K R C (Function.uncurry (ParameterBounds.D (ParameterBounds.D f)))

theorem Derivatives.mono {K : Set (Params r)} {f : Base ι → Coords r → Y}
    {R' C' : ℝ} (h : Derivatives K R C f) (hR : R' ≤ R) (hC : C ≤ C') :
    Derivatives K R' C' f :=
  ⟨h.value.mono hR hC, h.first.mono hR hC, h.second.mono hR hC⟩

theorem finite_derivatives {J : Type*} [Finite J] {K : Set (Params r)}
    {F : J → Base ι → Coords r → Y} (hK : IsCompact K)
    (hs : ∀ i, ∀ z ∈ K, ContDiffAt ℝ ∞ (Function.uncurry (F i)) z) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ i, Derivatives K R C (F i) := by
  let H (i : J) (z : Params r) :=
    (F i z.1 z.2, ParameterBounds.D (F i) z.1 z.2,
      ParameterBounds.D (ParameterBounds.D (F i)) z.1 z.2)
  have hh (i : J) (z : Params r) (hz : z ∈ K) : ContDiffAt ℝ ∞ (H i) z := by
    have h₀ := hs i z hz
    have h₁ := ParameterBounds.smooth_D h₀
    exact h₀.prodMk (h₁.prodMk (ParameterBounds.smooth_D h₁))
  obtain ⟨R,C,hR,hC,hb⟩ := ParameterBounds.finite_bounds (K := fun _ => K)
    (fun _ => hK) (F := H) hh
  exact ⟨R,C,hR,hC,fun i => ⟨(hb i).fst, (hb i).snd.fst, (hb i).snd.snd⟩⟩

theorem derivatives {K : Set (Params r)} {F : Base ι → Coords r → Y}
    (hK : IsCompact K) (hs : ∀ z ∈ K, ContDiffAt ℝ ∞ (Function.uncurry F) z) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ Derivatives K R C F := by
  obtain ⟨R,C,hR,hC,h⟩ := finite_derivatives (F := fun _ : Unit => F) hK (fun _ => hs)
  exact ⟨R,C,hR,hC,h ()⟩

end Bounds

/-- Uniform control persists on a positive closed neighbourhood of K in
joint parameter and section coordinates. -/
structure Estimates (a : Branch r k) (K : Set (Params r)) (R C : ℝ) : Prop where
  source : cthickening R K ⊆ a.source
  flight : Derivatives K R C a.flight
  time : Derivatives K R C (fun p y => a.time (p,y))
  matrix : ∀ i, Derivatives K R C (fun p => idealMatrix a p i)

theorem Estimates.regularAt {a : Branch r k} {K : Set (Params r)}
    (h : Estimates a K R C) {z : Params r} (hz : z ∈ cthickening R K) :
    RegularAt a z.1 z.2 C :=
  ⟨h.source hz, h.flight.first.size _ hz, h.flight.second.size _ hz,
    h.time.first.size _ hz, h.time.second.size _ hz, fun i => (h.matrix i).first.size _ hz,
    fun i => (h.matrix i).second.size _ hz⟩

theorem estimates_compact {a : Branch r k} {K : Set (Params r)}
    (hK : IsCompact K) (hin : K ⊆ a.source) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ Estimates a K R C := by
  obtain ⟨d,hd,hd'⟩ := hK.exists_cthickening_subset_open a.isOpen_source hin
  obtain ⟨R₁,C₁,hR₁,hC₁,h₁⟩ := derivatives (F := a.flight) hK
    (fun z hz => a.contDiffAt_map (hin hz))
  obtain ⟨R₂,C₂,hR₂,_,h₂⟩ := derivatives (F := fun p y => a.time (p,y)) hK
    (fun z hz => a.contDiffAt_time (hin hz))
  obtain ⟨R₃,C₃,hR₃,_,h₃⟩ := finite_derivatives (F := fun i p => idealMatrix a p i) hK
    (fun i z hz => smooth_transfer (hin hz) i)
  refine ⟨min d (min R₁ (min R₂ R₃)), max C₁ (max C₂ C₃),
    lt_min hd (lt_min hR₁ (lt_min hR₂ hR₃)), lt_max_of_lt_left hC₁, ?_⟩
  refine ⟨(cthickening_mono (min_le_left _ _) K).trans hd', ?_, ?_, ?_⟩
  · exact h₁.mono (min_le_of_right_le (min_le_left _ _)) (le_max_left _ _)
  · exact h₂.mono (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
      (le_max_of_le_right (le_max_left _ _))
  · exact fun i => (h₃ i).mono (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
      (le_max_of_le_right (le_max_right _ _))

theorem regular_compact {a : Branch r k} {K : Set (Params r)}
    (hK : IsCompact K) (hin : K ⊆ a.source) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, RegularAt a z.1 z.2 C := by
  obtain ⟨_,_,_,hC,h⟩ := estimates_compact hK hin
  exact ⟨_,hC,fun _ hz => h.regularAt (self_subset_cthickening K hz)⟩

/-- Application of the derivative bounds to every allowed perturbation of
a bilateral orbit. -/
structure Regular (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) (C R : ℝ) : Prop where
  left : ∀ n : ℤ, n < 0 → ∀ q, ‖q - x n‖ ≤ R → RegularAt b.left p q C
  middle : ∀ q, ‖q - x 0‖ ≤ R → RegularAt b.fly p q C
  right : ∀ n : ℤ, 0 < n → ∀ q, ‖q - x n‖ ≤ R → RegularAt b.right p (b.frame.symm q) C

theorem Regular.mono {C' R' : ℝ} (h : b.Regular p x C R) (hC : C ≤ C') (hR : R' ≤ R) :
    b.Regular p x C' R' :=
  ⟨fun n hn q hq => (h.left n hn q (hq.trans hR)).mono hC,
    fun q hq => (h.middle q (hq.trans hR)).mono hC,
    fun n hn q hq => (h.right n hn q (hq.trans hR)).mono hC⟩

theorem regular_near {A : Type*} [TopologicalSpace A] {c : A}
    {P : A → Base ι} {f : A → (ℤ →ᵇ Coords r)}
    (hin : ∀ j, visits (P c) (f c) j ⊆ b.source j)
    (hP : ContinuousAt P c) (hf : ContinuousAt f c) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ᶠ d in 𝓝 c, b.Regular (P d) (f d) C R := by
  obtain ⟨K, R, hR, hK, hs⟩ := compact_bundle hin hP hf
  obtain ⟨C₀,hC₀,ha⟩ := regular_compact (a := b.left) (hK 0).1 (fun _ hz => ((hK 0).2 hz).1)
  obtain ⟨C₁,_,hb⟩ := regular_compact (a := b.fly) (hK 1).1 (fun _ hz => ((hK 1).2 hz).1)
  obtain ⟨C₂,_,hc⟩ := regular_compact (a := b.right)
    ((hK 2).1.image b.smooth_target.continuous) (by
      rintro _ ⟨z,hz,rfl⟩
      exact ((hK 2).2 hz).1)
  refine ⟨max C₀ (max C₁ C₂),R,lt_max_of_lt_left hC₀,hR,?_⟩
  filter_upwards [hs] with d hd
  refine ⟨?_,fun q hq => (hb _ (hd 0 q hq)).mono (le_max_of_le_right (le_max_left _ _)),?_⟩
  · intro n hn q hq
    have hz := hd n q hq
    rw [tag_left hn] at hz
    exact (ha _ hz).mono (le_max_left _ _)
  · intro n hn q hq
    have hz := hd n q hq
    rw [tag_right hn] at hz
    exact (hc _ (mem_image_of_mem _ hz)).mono (le_max_of_le_right (le_max_right _ _))

theorem regular_of_inside (hin : ∀ j, visits p x j ⊆ b.source j) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ b.Regular p x C R := by
  obtain ⟨C,R,hC,hR,hreg⟩ := regular_near
    (P := fun _ : ℝ => p) (f := fun _ => x) (c := 0) hin continuousAt_const continuousAt_const
  exact ⟨C,R,hC,hR,hreg.self_of_nhds⟩

theorem finite_regular {J : Type*} [Finite J] {ι : J → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {r k : ∀ j, ι j}
    {b : ∀ j, Cut (r j) (k j)} {p : ∀ j, Base (ι j)} {x : ∀ j, ℤ →ᵇ Coords (r j)}
    (hin : ∀ j d, visits (p j) (x j) d ⊆ (b j).source d) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j, (b j).Regular (p j) (x j) C R := by
  choose C R _ hR hreg using fun j => regular_of_inside (hin j)
  have large : ∀ᶠ D in atTop, ∀ j, C j ≤ D := eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨D, hD, hD'⟩ := ((eventually_gt_atTop 0).and large).exists
  have small : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, s < R j :=
    eventually_all.mpr fun j => (gt_mem_nhds (hR j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hs'⟩ := (eventually_mem_nhdsWithin.and small).exists
  exact ⟨D,s,hD,hs,fun j => (hreg j).mono (hD' j) (hs' j).le⟩

end Kirchhoff.Cascade.Cut
