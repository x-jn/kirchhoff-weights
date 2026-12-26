module

public import Kirchhoff.Cascade.Cut
public import Kirchhoff.Cascade.SignLifts
public import Kirchhoff.Dynamics.MarkEmbedding

@[expose] public section

/-!
# Prescribed physical marks on both ends of a cut connection

Each end uses a full-period branch through the supported mark. Lifting
that mark with its fixed orientation gives a periodic point at nearby
frequencies. The branch window ensures that both the selected phase and
the entire physical duration agree with the continued return.
-/

noncomputable section

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark Factors MarkTemplates Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The endpoint data of a single edge, parameterized by its own active
frequencies. The assignments at the two ends can omit different modes. -/
def edge (r : Fin 4) (pair : Bool → Fin 2 ↪ ι) (h : ι → ℝ) : EdgeData :=
  (r, (h (pair false 0), h (pair false 1)), (h (pair true 0), h (pair true 1)))

/-- A prescribed physical state with its absent pairs set to zero. -/
def markedState (a : ℝ) (r : Fin 4) (pair : Bool → Fin 2 ↪ ι)
    (y : Key → Pair) (v : Bool → Fin 2 → ℝ) (d : Bool) (h : ι → ℝ) : State ι :=
  liftState (pair d) (signedState a y (v d) d (edge r pair h))

/-- The same physical period expressed in the clock of this edge. -/
def markedTime (a : ℝ) (r : Fin 4) (pair : Bool → Fin 2 ↪ ι)
    (T : Key → ℝ) (d : Bool) (h : ι → ℝ) : ℝ :=
  duration a T d (edge r pair h)

def markedLeft (a : ℝ) (r : Fin 4) (pair : Bool → Fin 2 ↪ ι)
    (y : Key → Pair) (v : Bool → Fin 2 → ℝ) (h : ι → ℝ) : Coords (pair false 0) :=
  read (pair false 0) (markedState a r pair y v false h)

def markedRight (a : ℝ) (r : Fin 4) (pair : Bool → Fin 2 ↪ ι)
    (b : Cut (pair false 0) (pair true 0))
    (y : Key → Pair) (v : Bool → Fin 2 → ℝ) (h : ι → ℝ) : Coords (pair false 0) :=
  b.frame (read (pair true 0) (markedState a r pair y v true h))

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_edge (r : Fin 4) (pair : Bool → Fin 2 ↪ ι) :
    Continuous (edge r pair) :=
  continuous_const.prodMk (((continuous_apply _).prodMk (continuous_apply _)).prodMk
    ((continuous_apply _).prodMk (continuous_apply _)))

omit [Fintype ι] [DecidableEq ι] in
theorem endpoint_edge (r : Fin 4) (pair : Bool → Fin 2 ↪ ι) (h : ι → ℝ) (d : Bool) :
    ∀ i, h (pair d i) = endpoint d (edge r pair h) i := by
  intro i
  cases d <;> fin_cases i <;> rfl

variable {a β E : ℝ} {r : Fin 4} {pair : Bool → Fin 2 ↪ ι}
  {T : Key → ℝ} {y : Key → Pair} {v : Bool → Fin 2 → ℝ}
  {V : Set Key} {d : Bool} {h h₀ : ι → ℝ}

omit [DecidableEq ι] in
theorem continuousAt_markedState (v : Bool → Fin 2 → ℝ)
    (hy : ContinuousOn y V) (hV : V ∈ 𝓝 (key a d (edge r pair h₀))) :
    ContinuousAt (markedState a r pair y v d) h₀ := by
  have hc : Continuous (liftState (pair d)) := by
    have hl : LipschitzWith 1 (liftState (pair d)) :=
      lipschitzWith_iff_norm_sub_le.mpr fun x z => by
        simpa using ModalTail.lift_norm_sub_le (pair d) x z
    exact hl.continuous
  have hs := (continuousOn_signedState (v d) hy
    (show MapsTo (key a d) (key a d ⁻¹' V) V from fun _ he => he)).continuousAt
      ((continuous_key a d).continuousAt.preimage_mem_nhds hV)
  exact hc.continuousAt.comp (hs.comp (continuous_edge r pair).continuousAt)

omit [Fintype ι] [DecidableEq ι] in
theorem continuousAt_markedTime (hT : ContinuousOn T V)
    (hV : V ∈ 𝓝 (key a d (edge r pair h₀))) :
    ContinuousAt (markedTime a r pair T d) h₀ := by
  have ht := (continuousOn_duration a hT
    (show MapsTo (key a d) (key a d ⁻¹' V) V from fun _ he => he)).continuousAt
      ((continuous_key a d).continuousAt.preimage_mem_nhds hV)
  exact ht.comp (continuous_edge r pair).continuousAt

omit [DecidableEq ι] in
theorem markedState_section (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hv : ∀ i, v d i ^ 2 = 1) (hf : v d 0 = 1) (hk : key a d (edge r pair h) ∈ V) :
    markedState a r pair y v d h ∈ sectionSet β E (pair d 0) := by
  have hs : signedState a y (v d) d (edge r pair h) ∈ sectionSet β E 0 :=
    SignLifts.section_reflect hv hf (hsec _ hk)
  simp only [markedState, sectionSet, mem_ofPred_eq, liftState_fst, liftState_snd, energy_liftState]
  exact hs

omit [DecidableEq ι] in
theorem markedState_periodic (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k)
    (hv : ∀ i, v d i ^ 2 = 1) (hk : key a d (edge r pair h) ∈ V) :
    Function.Periodic (flow β h (markedState a r pair y v d h)) (markedTime a r pair T d h) :=
  periodic_lift (pair d) (endpoint_edge r pair h d) (signed_period hv hret hk)

/-- On a physical positive-velocity section a full-period hit in the
chosen window is the selected branch. -/
theorem return_in_window {i : ι} (B : Branch i i) {z : State ι} {t : ℝ}
    (hs : z ∈ sectionSet β E i) (hp : (params β E h, read i z) ∈ B.source)
    (hw : t ∈ B.window) (hr : Function.Periodic (flow β h z) t) :
    let q := (params β E h, read i z)
    start q = z ∧ B.time q = t ∧ B.map q = q.2 := by
  intro q
  have hstart : start q = z := lift_read hs
  have hit : arc q t = z := by
    change flow β h (start q) t = z
    rw [hstart]
    simpa only [zero_add, flow_zero] using hr 0
  have hzero : height i (q,t) = 0 := (congrArg (fun u => u.1 i) hit).trans hs.1
  have he : B.time q = t := (B.unique _ hp _ hw).mp hzero
  refine ⟨hstart, he, ?_⟩
  rw [Branch.map, Branch.hit, he, hit]

theorem markedPoint_continuous (β E : ℝ) (v : Bool → Fin 2 → ℝ)
    (hy : ContinuousOn y V) (hV : V ∈ 𝓝 (key a d (edge r pair h₀))) :
    ContinuousAt (fun h => (params β E h, read (pair d 0) (markedState a r pair y v d h))) h₀ :=
  (continuousAt_const.prodMk continuousAt_id).prodMk
    ((contDiff_read _ 1).continuous.continuousAt.comp (continuousAt_markedState v hy hV))

/-- The same oriented crossing stays in the source of the branch. Its
continued full period stays in the same open window. -/
theorem marked_branch (B : Branch (pair d 0) (pair d 0))
    (hV : V ∈ 𝓝 (key a d (edge r pair h₀)))
    (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k)
    (hv : ∀ i, v d i ^ 2 = 1) (hf : v d 0 = 1)
    (hs : (params β E h₀, read (pair d 0) (markedState a r pair y v d h₀)) ∈ B.source)
    (ht : B.time (params β E h₀, read (pair d 0) (markedState a r pair y v d h₀)) =
      markedTime a r pair T d h₀) :
    ∀ᶠ h in 𝓝 h₀,
      let q := (params β E h, read (pair d 0) (markedState a r pair y v d h))
      q ∈ B.source ∧ start q = markedState a r pair y v d h ∧
      B.time q = markedTime a r pair T d h ∧ B.map q = q.2 := by
  have hw : markedTime a r pair T d h₀ ∈ B.window := ht ▸ B.time_mem _ hs
  filter_upwards [((continuous_key a d).comp (continuous_edge r pair)).continuousAt.eventually hV,
    (markedPoint_continuous β E v hy hV).eventually (B.isOpen_source.mem_nhds hs),
    (continuousAt_markedTime hT hV).eventually (B.isOpen_window.mem_nhds hw)]
    with h hk hsrc hwin
  exact ⟨hsrc, return_in_window B (markedState_section hsec hv hf hk)
    hsrc hwin (markedState_periodic hret hv hk)⟩

variable (b : Cut (pair false 0) (pair true 0))

theorem target_markedRight (β E a : ℝ) (r : Fin 4) (y : Key → Pair)
    (v : Bool → Fin 2 → ℝ) (h : ι → ℝ) :
    b.target (params β E h, b.markedRight a r pair y v h) =
      (params β E h, read (pair true 0) (markedState a r pair y v true h)) := by
  simp only [target, markedRight, ContinuousLinearEquiv.symm_apply_apply]

theorem prescribed_marks
    (hV : ∀ d, V ∈ 𝓝 (key a d (edge r pair h₀)))
    (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k)
    (hv : ∀ d i, v d i ^ 2 = 1) (hf : ∀ d, v d 0 = 1)
    (hl : b.Fixed 0 (params β E h₀) (markedLeft a r pair y v h₀))
    (hu : b.Fixed 2 (params β E h₀) (b.markedRight a r pair y v h₀))
    (hL : b.time 0 (params β E h₀, markedLeft a r pair y v h₀) =
      markedTime a r pair T false h₀)
    (hR : b.time 2 (params β E h₀, b.markedRight a r pair y v h₀) =
      markedTime a r pair T true h₀) :
    ContinuousAt (markedLeft a r pair y v) h₀ ∧
    ContinuousAt (b.markedRight a r pair y v) h₀ ∧
    ∀ᶠ h in 𝓝 h₀,
      let p := params β E h
      let l := markedLeft a r pair y v h
      let u := b.markedRight a r pair y v h
      b.Fixed 0 p l ∧ b.Fixed 2 p u ∧
      b.time 0 (p,l) = markedTime a r pair T false h ∧
      b.time 2 (p,u) = markedTime a r pair T true h ∧
      start (p,l) = markedState a r pair y v false h ∧
      start (b.target (p,u)) = markedState a r pair y v true h := by
  refine ⟨(markedPoint_continuous β E v hy (hV false)).snd,
    b.frame.continuous.continuousAt.comp (markedPoint_continuous β E v hy (hV true)).snd, ?_⟩
  have hr : b.target (params β E h₀, b.markedRight a r pair y v h₀) ∈ b.right.source :=
    hu.mem.1
  have ht : b.right.time (b.target (params β E h₀, b.markedRight a r pair y v h₀)) =
      markedTime a r pair T true h₀ := hR
  rw [b.target_markedRight] at hr ht
  have hleft := marked_branch b.left (hV false) hy hT hsec hret (hv false) (hf false) hl.mem.1 hL
  have hright := marked_branch b.right (hV true) hy hT hsec hret (hv true) (hf true) hr ht
  have hposL : 0 < markedTime a r pair T false h₀ := hl.mem.2.trans_eq hL
  have hposR : 0 < markedTime a r pair T true h₀ := hu.mem.2.trans_eq hR
  filter_upwards [hleft, hright,
    (continuousAt_markedTime hT (hV false)).eventually (Ioi_mem_nhds hposL),
    (continuousAt_markedTime hT (hV true)).eventually (Ioi_mem_nhds hposR)]
    with h hl' hu' hpL hpR
  obtain ⟨hlmem, hlstart, hlτ, hlmap⟩ := hl'
  obtain ⟨humem, hustart, huτ, humap⟩ := hu'
  have htgt := b.target_markedRight β E a r y v h
  rw [← htgt] at humem hustart huτ humap
  refine ⟨⟨⟨hlmem, lt_of_lt_of_eq hpL hlτ.symm⟩, hlmap.symm⟩,
    ⟨⟨humem, lt_of_lt_of_eq hpR huτ.symm⟩, ?_⟩, hlτ, huτ, hlstart, hustart⟩
  have htgt' := congrArg Prod.snd htgt
  exact congrArg b.frame (htgt'.symm.trans humap.symm)

end Kirchhoff.Cascade.Cut
