module

public import Kirchhoff.Cascade.SpectralMargin
public import Kirchhoff.Cascade.SignedBlock
public import Kirchhoff.Cascade.CutMarks
public import Kirchhoff.Cascade.CutFrame
public import Kirchhoff.Cascade.CutProfile

@[expose] public section

/-!
# Endpoint tables for a physical cut

The entries of a table are evaluated on the two-mode marked branch in
its own clock. They give the actual diagonal blocks on each signed ambient
section. A target is placed in source order by the same permutation as
the connection. Hyperbolicity on a compact neighborhood follows from
strict inequalities at the nominal marks.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark MarkTemplates
open Factors

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The supported section parameter at one end, in its own time unit. -/
def supportPoint (β E a : ℝ) (r : Fin 4) (pair : Bool → Fin 2 ↪ ι)
    (y : Key → Pair) (d : Bool) (h : ι → ℝ) : Point :=
  let k := key a d (edge r pair h)
  atSection β E k.2 (y k)

/-- Physical pair operators in the actual order of the selected end. -/
def endpointTable (β E a : ℝ) (r : Fin 4) (pair : Bool → Fin 2 ↪ ι)
    (B : Fin 4 → Return) (y : Key → Pair) (d : Bool) (h : ι → ℝ) :
    S (pair d 0) → Directions.PairOp :=
  (B (phase d r)).modalBlock (pair d) (supportPoint β E a r pair y d h) h
    (a ^ offset d r) Trial.planarInternal

variable {β E a : ℝ} {r : Fin 4} {pair : Bool → Fin 2 ↪ ι}
  {B : Fin 4 → Return} {y : Key → Pair} {T : Key → ℝ}
  {v : Bool → Fin 2 → ℝ} {d : Bool} {h h₀ : ι → ℝ} {V : Set Key}


omit [Fintype ι] [DecidableEq ι] in
theorem supportPoint_freq (ha : 0 < a) (i : Fin 2) :
    h (pair d i) = a ^ offset d r * (supportPoint β E a r pair y d h).1.2 i := by
  change _ = a ^ offset d r * ((a ^ offset d r)⁻¹ * endpoint d (edge r pair h) i)
  rw [mul_inv_cancel_left₀ (pow_pos ha _).ne']
  exact endpoint_edge r pair h d i

omit [Fintype ι] in
theorem signed_mark_read (β E : ℝ) (v : Bool → Fin 2 → ℝ) :
    read (pair d 0) (markedState a r pair y v d h) =
      v d 1 • includeCoords (pair d) 0 (supportPoint β E a r pair y d h).2 := by
  rw [markedState, read_liftState, ← map_smul]
  apply congrArg (includeCoords (pair d) 0)
  funext i
  have hi : i.val = 1 := by have hn := i.property; omega
  simp only [signedState, reflectPairs, Mark.read, Pi.smul_apply, hi, supportPoint, atSection]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem continuousAt_supportPoint (β E : ℝ)
    (hy : ContinuousOn y V) (hV : V ∈ 𝓝 (key a d (edge r pair h₀))) :
    ContinuousAt (supportPoint β E a r pair y d) h₀ := by
  have hk := ((continuous_key a d).comp (continuous_edge r pair)).continuousAt (x := h₀)
  have hc := (hy.continuousAt hV).comp_of_eq hk rfl
  exact (continuousAt_const.prodMk hk.snd).prodMk
    ((contDiff_read _ 1).continuous.continuousAt.comp hc)


theorem table_derivative (ha : 0 < a)
    (hp : supportPoint β E a r pair y d h ∈ (B (phase d r)).source)
    (ht : (B (phase d r)).time (supportPoint β E a r pair y d h) = T (key a d (edge r pair h)))
    (hs : v d 1 ^ 2 = 1) (b : Branch (pair d 0) (pair d 0))
    (hc : (params β E h, read (pair d 0) (markedState a r pair y v d h)) ∈ b.source)
    (hw : markedTime a r pair T d h ∈ b.window)
    (x : Coords (pair d 0)) (i : S (pair d 0)) :
    fderiv ℝ (b.flight (params β E h)) (read (pair d 0) (markedState a r pair y v d h)) x i =
      endpointTable β E a r pair B y d h i (x i) := by
  rw [signed_mark_read β E v] at hc ⊢
  apply (B (phase d r)).fderiv_signed_modalBlock (pair d) b hp
    (supportPoint_freq ha) (pow_pos ha _) hs hc _ Trial.planarInternal CutFrame.planar_unique
  rw [ht]
  exact hw


omit [Fintype ι] in
theorem continuousAt_endpointTable
    (hp : supportPoint β E a r pair y d h₀ ∈ (B (phase d r)).source)
    (hc : ContinuousAt (supportPoint β E a r pair y d) h₀)
    (i : S (pair d 0)) :
    ContinuousAt (fun h => endpointTable β E a r pair B y d h i) h₀ := by
  let q := supportPoint β E a r pair y d
  let b := B (phase d r)
  by_cases hi : i = unmarkedEmbedding (pair d) 0 Trial.planarInternal
  · subst i
    simp only [endpointTable, Branch.modalBlock_internal]
    exact (b.continuousAt_internalBlock hp Trial.planarInternal).comp_of_eq hc rfl
  · simp only [endpointTable, Branch.modalBlock, ite_eq_right hi]
    have hs := (contDiffAt_start (b.valid hp)).continuousAt.comp_of_eq hc rfl
    have ht := (b.contDiffAt_time hp).continuousAt.comp_of_eq hc rfl
    have hρ : ContinuousAt (fun h : ι → ℝ => h i.val / a ^ offset d r) h₀ :=
      (continuous_apply i.val).continuousAt.div_const _
    let v := fun h => (((((q h).1.1.1, (q h).1.2), start (q h)),
      h i.val / a ^ offset d r), b.time (q h))
    have hv : ContinuousAt v h₀ :=
      ((((hc.fst.fst.fst.prodMk hc.fst.snd).prodMk hs).prodMk hρ).prodMk ht)
    have he := (contDiff_passiveTransfer_joint (ι := Fin 2)).continuous.continuousAt.comp'
      (f := v) hv
    exact he

omit [Fintype ι] in
/-- The two tests at the nominal mark refer to the supported plane
and to the actually absent frequencies, respectively. -/
theorem endpointTable_block
    (hp : supportPoint β E a r pair y d h₀ ∈ (B (phase d r)).source)
    (hh : ∀ i, (key a d (edge r pair h₀)).2 i ≠ 0)
    (hint : Hyperbolic.Saddle ((B (phase d r)).internalBlock
      (supportPoint β E a r pair y d h₀) Trial.planarInternal))
    (hT : 0 ≤ (B (phase d r)).time (supportPoint β E a r pair y d h₀))
    (hout : ∀ i ∉ range (pair d), 2 < |Hill.trace
      (Hill.profile β (key a d (edge r pair h₀)).2 (start (supportPoint β E a r pair y d h₀)))
      ((B (phase d r)).time (supportPoint β E a r pair y d h₀)) (h₀ i / a ^ offset d r)|)
    (l : S (pair d 0)) :
    MarkedFrames.Block (endpointTable β E a r pair B y d h₀ l) :=
  (B (phase d r)).modalBlock_hyperbolic (pair d) hp hh Trial.planarInternal
    CutFrame.planar_unique hint hT hout l


/-- All internal and absent blocks stay hyperbolic while the active
frequencies vary independently near their nominal values. -/
theorem eventually_endpointTable
    (hV : IsOpen V) (hy : ContinuousOn y V) (hk : key a d (edge r pair h₀) ∈ V)
    (hp : supportPoint β E a r pair y d h₀ ∈ (B (phase d r)).source)
    (hh : ∀ i, (key a d (edge r pair h₀)).2 i ≠ 0)
    (hB : ∀ i, MarkedFrames.Block (endpointTable β E a r pair B y d h₀ i)) :
    ∀ᶠ h in 𝓝 h₀, key a d (edge r pair h) ∈ V ∧
      ∀ i, ContinuousAt (fun w => endpointTable β E a r pair B y d w i) h ∧
        MarkedFrames.Block (endpointTable β E a r pair B y d h i) := by
  have hkey := ((continuous_key a d).comp (continuous_edge r pair)).continuousAt (x := h₀)
  have hc := continuousAt_supportPoint β E hy (hV.mem_nhds hk)
  have hn : ∀ᶠ h in 𝓝 h₀, ∀ i, (key a d (edge r pair h)).2 i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).continuousAt.comp hkey.snd).eventually_ne (hh i)
  have htr : ∀ᶠ h in 𝓝 h₀, ∀ i, 2 < |Hyperbolic.tr
      (endpointTable β E a r pair B y d h i)| := by
    apply eventually_all.mpr
    intro i
    have hi := continuousAt_endpointTable hp hc i
    have hx := hi.clm_apply (continuousAt_const (y := Hyperbolic.e₁))
    have hv := hi.clm_apply (continuousAt_const (y := Hyperbolic.e₂))
    exact (hx.fst.add hv.snd).abs.tendsto.eventually_const_lt (hB i).2
  filter_upwards [hkey.eventually (hV.mem_nhds hk),
    hc.eventually ((B (phase d r)).isOpen_source.mem_nhds hp), hn, htr] with h hk' hp' hh' htr'
  refine ⟨hk', fun i => ⟨continuousAt_endpointTable hp'
    (continuousAt_supportPoint β E hy (hV.mem_nhds hk')) i, ?_, htr' i⟩⟩
  exact (B (phase d r)).modalBlock_area (pair d) hp' hh' h (a ^ offset d r)
    Trial.planarInternal CutFrame.planar_unique i

/-- The common margin does not depend on the supports, parameters, or
orientations of any other edges that will use this end. -/
theorem endpoint_margin {W : Set (ι → ℝ)} (hW : IsCompact W)
    (h : ∀ h ∈ W, ∀ i, ContinuousAt (fun w => endpointTable β E a r pair B y d w i) h ∧
      MarkedFrames.Block (endpointTable β E a r pair B y d h i)) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ h ∈ W, MarkedFrames.Margin (endpointTable β E a r pair B y d h) ν ν :=
  MarkedFrames.compact_margin hW (fun i x hh => (h x hh i).1.continuousWithinAt)
    (fun x hx i => (h x hx i).2)


variable (b : Cut (pair false 0) (pair true 0))

theorem left_endpoint_blocks (ha : 0 < a)
    (hp : supportPoint β E a r pair y false h ∈ (B (phase false r)).source)
    (ht : (B (phase false r)).time (supportPoint β E a r pair y false h) =
      T (key a false (edge r pair h)))
    (hs : v false 1 ^ 2 = 1)
    (hl : b.Fixed 0 (params β E h) (markedLeft a r pair y v h))
    (hL : b.time 0 (params β E h, markedLeft a r pair y v h) = markedTime a r pair T false h)
    (x : Coords (pair false 0)) (i : S (pair false 0)) :
    fderiv ℝ (fun z => b.map 0 (params β E h,z)) (markedLeft a r pair y v h) x i =
      endpointTable β E a r pair B y false h i (x i) := by
  have hc : (params β E h, markedLeft a r pair y v h) ∈ b.left.source := hl.mem.1
  have hw : markedTime a r pair T false h ∈ b.left.window := by
    rw [← hL]
    exact b.left.time_mem _ hc
  exact table_derivative ha hp ht hs b.left hc hw x i

theorem right_endpoint_blocks (ha : 0 < a)
    (hp : supportPoint β E a r pair y true h ∈ (B (phase true r)).source)
    (ht : (B (phase true r)).time (supportPoint β E a r pair y true h) =
      T (key a true (edge r pair h)))
    (hs : v true 1 ^ 2 = 1)
    (hu : b.Fixed 2 (params β E h) (b.markedRight a r pair y v h))
    (hR : b.time 2 (params β E h, b.markedRight a r pair y v h) = markedTime a r pair T true h)
    (e : S (pair false 0) ≃ S (pair true 0)) (hf : b.frame = CutFrame.transport e)
    (x : Coords (pair false 0)) (i : S (pair false 0)) :
    fderiv ℝ (fun z => b.map 2 (params β E h,z)) (b.markedRight a r pair y v h) x i =
      endpointTable β E a r pair B y true h (e i) (x i) := by

  have hc : b.target (params β E h, b.markedRight a r pair y v h) ∈ b.right.source :=
    hu.mem.1
  have hw : markedTime a r pair T true h ∈ b.right.window := by
    rw [← hR]
    exact b.right.time_mem _ hc
  rw [target_markedRight] at hc
  refine hu.right_blocks e hf (T := endpointTable β E a r pair B y true h) ?_ x i
  intro w j
  rw [markedRight, ContinuousLinearEquiv.symm_apply_apply]
  exact table_derivative ha hp ht hs b.right hc hw w j

end Kirchhoff.Cascade.Cut
