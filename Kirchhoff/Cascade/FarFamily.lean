module

public import Kirchhoff.Cascade.FarDomain
public import Kirchhoff.Cascade.SelectedCells
public import Kirchhoff.Cascade.SignedReference
public import Kirchhoff.Cascade.SignedWindows
public import Kirchhoff.Cascade.TrialEdgeData

@[expose] public section

/-!
# The trial family for selected periodic frequencies

Use the chronological sign at each active cut, allowing both signs of
every residue. The selected passive trajectory has exactly the same
coefficient and times as the signed trajectory. At an adjacent edge the
common marked state is recorded in the shared slot.
-/

noncomputable section

namespace Kirchhoff.Cascade.CutAssembly

open Set Filter Factors MarkTemplates Modal Modal.Mark
open EdgeTypes (K signs tags signedMark signedCut signedPath periodTable)
open EdgeSampling (selectedRoute connections)

variable {a f g β E d D μ : ℝ} {y : Key → Pair} {T : Key → ℝ}
  {B : Fin 4 → Return} {V : Set Key} {P : System a f g β E y T}
  {p : ℕ} [NeZero p] {b : Values p} {S : Set EdgeData}

theorem signed_windows (hframe : ∀ r, (P r).b.frame = CutFrame.frame r)
    (hb : ∀ m, edgeData a f g b m ∈ room P d D) (k : K p Bool) :
    (signedCut P k).Windows (EdgeSampling.base β E a f g b k)
      (signedPath P b hframe k) D d d d d :=
  (hb k.1.val).2.signed (EdgeTypes.edgeSign_unit k) (EdgeTypes.edgeSign_first k false)
    (EdgeTypes.edgeSign_first k true) (EdgeTypes.frame_norm P hframe (EdgeTypes.phase k))


/-- Every entry in this family is a function of the original continued
cut and the array of frequencies used in the passive exclusions. -/
abbrev selectedFamily (P : System a f g β E y T) (B : Fin 4 → Return)
    (d D μ : ℝ) (b : Values p) (hframe : ∀ r, (P r).b.frame = CutFrame.frame r) :=
  EdgeSampling.Family β E a f g D d d d d μ b (tags (signs P)) (signedCut P)
    (signedPath P b hframe) (signedMark P b false) (signedMark P b true)
    (fun k => (P (EdgeTypes.phase k)).μ) (fun k => (P (EdgeTypes.phase k)).C)
    (fun k => (P (EdgeTypes.phase k)).K) (connections P b)
    (periodTable β E a f g b y B false) (periodTable β E a f g b y B true)

theorem ReturnsOn.signs (h : ReturnsOn a f g β E V y T B) (ha : 0 < a)
    (P : System a f g β E y T) (r : Fin 4) (s : Bool) :
    EdgeTypes.signs P r s 0 = 1 :=
  EdgeTypes.signs_first P ha (fun r => h.section_mem _ (mem_of_mem_nhds (h.near r))) r s

/-- The continued family yields all inputs to the physical matching
theorem for every repetition period and every selected frequency array. -/
theorem ReturnsOn.realize (h : ReturnsOn a f g β E V y T B)
    (hframe : ∀ r, (P r).b.frame = CutFrame.frame r) (ha : 0 < a)
    (hμ : ∀ r, μ ≤ (P r).μ) (hs : S ⊆ domain P B d D μ)
    (hS : ∀ m, edgeData a f g b m ∈ S) (hV : ∀ s, MapsTo (key a s) S V)
    (hU : (selectedRoute P b).U = physicalPeriods a f g b (coeffAt β a f g b y)
      (physicalDuration a f g b T)) :
    selectedFamily P B d D μ b hframe := by
  have hb := fun m => hs (hS m)
  have he := fun m => domain_subset (hb m)
  have hf := h.edge hS hV
  refine ⟨EdgeTypes.signed_frame P hframe, EdgeTypes.signed_continued P b ha he hframe,
    fun k => hμ _, signed_windows hframe (fun m => (hb m).1),
    EdgeTypes.signed_supported P b false, EdgeTypes.signed_supported P b true,
    EdgeTypes.signed_joined P b ha (h.signs ha P),
    EdgeSampling.signed_samples P hframe ha he _, ?_,
    fun _ _ => h.geometry ha hS hV _ hU⟩
  exact EdgeTypes.active_profiles (η := μ) P b ha he hframe
    (fun k s => (hf k s).1) (fun k s => (hf k s).2) hμ le_rfl
    (fun k s => ((hb k.1.val).2 s).1) (fun k s => ((hb k.1.val).2 s).2)

end Kirchhoff.Cascade.CutAssembly
