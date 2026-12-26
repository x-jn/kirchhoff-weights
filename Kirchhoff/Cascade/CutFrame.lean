module

public import Kirchhoff.Cascade.ActiveSections
public import Kirchhoff.Cascade.MarkedDiagonal
public import Kirchhoff.Cascade.Cut
public import Kirchhoff.Cascade.ProfileFlight
public import Kirchhoff.Cascade.TrialFrequencies
public import Kirchhoff.Slow.PhysicalOrder

@[expose] public section

/-!
# Retained coordinates at the two ends of a physical cut

A switching flight exchanges one pair of modes. Its section coordinates
are the pairs other than the omitted mode, in the numbering of the source.
The same permutation both identifies the omitted modes and identifies the
two internal slots. A planar flight has no external slot.
-/

noncomputable section

namespace Kirchhoff.Cascade.CutFrame

open Modal Modal.Mark MarkTemplates Trial.ProfileFlight
open Slow.Section (Side)

section Reindex

variable {ι : Type} [Fintype ι] [DecidableEq ι] {o p : ι}

/-- Restrict a relabeling of modal pairs to the retained section coordinates. -/
def retained (σ : Equiv.Perm ι) (hp : σ o = p) : Axis o ≃ Axis p :=
  σ.subtypeEquiv (fun i => by rw [← hp, σ.injective.ne_iff])

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem retained_val (σ : Equiv.Perm ι) (hp : σ o = p) (i : Axis o) :
    (retained σ hp i).val = σ i := rfl

/-- Read the physical target in the source numbering. -/
def transport (e : Axis o ≃ Axis p) : Coords p ≃L[ℝ] Coords o :=
  (coordinates e).symm.toContinuousLinearEquiv

@[simp] theorem transport_apply (e : Axis o ≃ Axis p) (q : Coords p) (i : Axis o) :
    transport e q i = q (e i) := rfl

@[simp] theorem transport_symm_apply (e : Axis o ≃ Axis p) (q : Coords o) (i : Axis p) :
    (transport e).symm q i = q (e.symm i) := rfl

@[simp] theorem norm_transport (e : Axis o ≃ Axis p) (q : Coords p) :
    ‖transport e q‖ = ‖q‖ := (coordinates e).symm.norm_map q

@[simp] theorem norm_transport_symm (e : Axis o ≃ Axis p) (q : Coords o) :
    ‖(transport e).symm q‖ = ‖q‖ := (coordinates e).norm_map q

theorem transport_include (j l : Fin 2 ↪ ι) (σ : Equiv.Perm ι)
    (he : ∀ i, σ (j i) = l i) (q : Coords (0 : Fin 2)) :
    transport (retained σ (he 0)) (includeCoords l 0 q) = includeCoords j 0 q := by
  funext u
  rw [transport_apply]
  by_cases hu : u.val ∈ Set.range j
  · obtain ⟨i, hi⟩ := hu
    have hi0 : i ≠ 0 := by rintro rfl; exact u.property hi.symm
    let v : Axis (0 : Fin 2) := ⟨i, hi0⟩
    have hj : u = unmarkedEmbedding j 0 v := Subtype.ext hi.symm
    have hl : retained σ (he 0) u = unmarkedEmbedding l 0 v :=
      Subtype.ext ((congrArg σ hi.symm).trans (he i))
    rw [hl, includeCoords_eval, hj, includeCoords_eval]
  · have hv : (retained σ (he 0) u).val ∉ Set.range l := by
      rintro ⟨i, hi⟩
      exact hu ⟨i, σ.injective ((he i).trans hi)⟩
    rw [includeCoords_zero l 0 _ hv, includeCoords_zero j 0 _ hu]

end Reindex

/-- The two switching rows, labeled by the mode being replaced. -/
def switchPerm : Side → Equiv.Perm (Fin 3)
  | .low => Equiv.swap 0 2
  | .high => Equiv.swap 1 2

def support : Side → Bool → Fin 2 ↪ Fin 3
  | _, false => Fin.castSuccEmb
  | .low, true => Factors.embedPair true 0
  | .high, true => Factors.embedPair true 2

abbrev target (s : Side) : Fin 3 := support s true 0

theorem switch_support (s : Side) (i : Fin 2) :
    switchPerm s (Fin.castSuccEmb i) = support s true i := by
  cases s <;> fin_cases i <;> rfl

def switchAxis (s : Side) : Axis (0 : Fin 3) ≃ Axis (target s) :=
  retained (switchPerm s) (switch_support s 0)

def switchFrame (s : Side) : Coords (target s) ≃L[ℝ] Coords (0 : Fin 3) :=
  transport (switchAxis s)

@[simp] theorem switchAxis_val (s : Side) (i : Axis (0 : Fin 3)) :
    (switchAxis s i).val = switchPerm s i := rfl

@[simp] theorem switchFrame_apply (s : Side) (x : Coords (target s)) (i : Axis (0 : Fin 3)) :
    switchFrame s x i = x (switchAxis s i) := rfl

@[simp] theorem switchFrame_include (s : Side) (q : Coords (0 : Fin 2)) :
    switchFrame s (includeCoords (support s true) 0 q) =
      includeCoords Fin.castSuccEmb 0 q :=
  transport_include Fin.castSuccEmb (support s true) (switchPerm s) (switch_support s) q

@[simp] theorem switchFrame_symm_include (s : Side) (q : Coords (0 : Fin 2)) :
    (switchFrame s).symm (includeCoords Fin.castSuccEmb 0 q) =
      includeCoords (support s true) 0 q :=
  (switchFrame s).symm_apply_eq.mpr (switchFrame_include s q).symm

abbrev r (d : Fin 4) := inclusion false d 0
abbrev k (d : Fin 4) := inclusion true d 0

def inside (dst : Bool) (d : Fin 4) : Axis (inclusion dst d 0) :=
  unmarkedEmbedding (inclusion dst d) 0 ⟨1, by decide⟩

def swap : (d : Fin 4) → Equiv.Perm (Fin (modes d))
  | 0 => switchPerm .low
  | 1 => Equiv.refl _
  | 2 => switchPerm .high
  | 3 => Equiv.refl _

theorem swap_inclusion (d : Fin 4) (j : Fin 2) :
    swap d (inclusion false d j) = inclusion true d j := by
  fin_cases d <;> fin_cases j <;> rfl

def axis (d : Fin 4) : Axis (r d) ≃ Axis (k d) :=
  retained (swap d) (swap_inclusion d 0)

def frame (d : Fin 4) : Coords (k d) ≃L[ℝ] Coords (r d) :=
  transport (axis d)

@[simp] theorem axis_val (d : Fin 4) (j : Axis (r d)) : (axis d j).val = swap d j := rfl

@[simp] theorem axis_inside (d : Fin 4) : axis d (inside false d) = inside true d :=
  Subtype.ext (swap_inclusion d 1)

@[simp] theorem frame_apply (d : Fin 4) (x : Coords (k d)) (i : Axis (r d)) :
    frame d x i = x (axis d i) := rfl

@[simp] theorem frame_symm_apply (d : Fin 4) (x : Coords (r d)) (i : Axis (k d)) :
    (frame d).symm x i = x ((axis d).symm i) := rfl

@[simp] theorem frame_include (d : Fin 4) (q : Coords (0 : Fin 2)) :
    frame d (includeCoords (inclusion true d) 0 q) = includeCoords (inclusion false d) 0 q :=
  transport_include _ _ (swap d) (swap_inclusion d) q

@[simp] theorem frame_symm_include (d : Fin 4) (q : Coords (0 : Fin 2)) :
    (frame d).symm (includeCoords (inclusion false d) 0 q) = includeCoords (inclusion true d) 0 q :=
  (frame d).symm_apply_eq.mpr (frame_include d q).symm

@[simp] theorem frame_restrict (d : Fin 4) (q : Coords (k d)) :
    restrictCoords (inclusion false d) 0 (frame d q) = restrictCoords (inclusion true d) 0 q := by
  funext i
  exact congrArg q (Subtype.ext (swap_inclusion d i.val))

theorem axis_numbering (d : Fin 4) {m : ℕ} (h : Fintype.card (Axis (r d)) = Trial.slotCount m)
    (h' : Fintype.card (Axis (k d)) = Trial.slotCount m) :
    axis d = numbering (inside false d) (inside true d) h h' := by
  simpa only [axis_inside] using (numbering_unique (axis d) (inside false d) h h').symm

/-- The two switch cuts agree definitionally with the two triple charts. -/
theorem frame_low : frame 0 = switchFrame .low := rfl
theorem frame_high : frame 2 = switchFrame .high := rfl

@[simp] theorem frame_planar_one (q : Coords (k 1)) : frame 1 q = q := rfl
@[simp] theorem frame_planar_three (q : Coords (k 3)) : frame 3 q = q := rfl

@[simp] theorem norm_frame (d : Fin 4) (q : Coords (k d)) : ‖frame d q‖ = ‖q‖ :=
  norm_transport _ q

@[simp] theorem norm_frame_symm (d : Fin 4) (q : Coords (r d)) :
    ‖(frame d).symm q‖ = ‖q‖ := norm_transport_symm _ q

@[simp] theorem norm_switchFrame (s : Side) (q : Coords (target s)) :
    ‖switchFrame s q‖ = ‖q‖ := norm_transport _ q

def external (s : Side) : Axis (target s) :=
  switchAxis s ⟨2, by decide⟩

@[simp] theorem external_low : (external .low).val = 0 := rfl
@[simp] theorem external_high : (external .high).val = 1 := rfl

theorem external_not_mem (s : Side) : (external s).val ∉ Set.range (support s true) := by
  rintro ⟨i, hi⟩
  cases s <;> fin_cases i <;> contradiction

theorem switchAxis_inside (s : Side) :
    switchAxis s Trial.chartInternal = unmarkedEmbedding (support s true) 0 ⟨1, by decide⟩ :=
  Subtype.ext (switch_support s 1)

theorem switchFrame_inside (s : Side) (q : Coords (target s)) :
    switchFrame s q Trial.chartInternal =
      q (unmarkedEmbedding (support s true) 0 ⟨1, by decide⟩) := by
  rw [switchFrame_apply, switchAxis_inside]

theorem switchFrame_outside (s : Side) (q : Coords (target s)) :
    switchFrame s q ⟨2, by decide⟩ = q (external s) := rfl

theorem slot_count (dst : Bool) (d : Fin 4) :
    Fintype.card (Axis (inclusion dst d 0)) = Trial.slotCount d.val := by
  cases dst <;> fin_cases d <;> decide

theorem slot_count_at (dst : Bool) (m : ℕ) :
    Fintype.card (Axis (inclusion dst (Fin.ofNat 4 m) 0)) = Trial.slotCount m := by
  rw [slot_count]
  simp only [Trial.slotCount, Fin.val_ofNat]
  split <;> split <;> omega

theorem axis_numbering_at (m : ℕ) :
    let d := Fin.ofNat 4 m
    axis d = numbering (inside false d) (inside true d) (slot_count_at false m)
      (slot_count_at true m) :=
  axis_numbering _ _ _

/-- Source and target charts have exactly the same slot locations under
the relabeling used by the trial nodes. -/
theorem slot_compatibility (d : Fin 4) {N : ℕ} {w : ℕ → ℕ} (t : Trial.Node N w)
    (hs : Fintype.card (Axis (r d)) = Trial.slotCount (Trial.edge t))
    (ht : Fintype.card (Axis (k d)) = Trial.slotCount (Trial.edge t)) (j : Axis (r d)) :
    Trial.profileSlot t (inside true d) ht (axis d j) =
      Trial.profileSlot t (inside false d) hs j := by
  simpa only [axis_inside] using profileSlot_natural (axis d) t (inside false d) hs ht j

section TrialFlight

open Trial

def switchSide (m : ℕ) : Side := if m % 4 = 0 then .low else .high

theorem switchPerm_eq (m : ℕ) :
    switchPerm (switchSide m) = flightSwap m (0 : Fin 3) 1 2 := by
  unfold switchSide flightSwap
  split <;> rfl

variable {N : ℕ} {w : ℕ → ℕ} {u v : Trial.Node N w}

theorem trial_switch (huv : Step u v) (hc : Trial.chart u ≠ Trial.chart v)
    (hu : edge u % 2 = 0) (hv : edge v % 2 = 0) (j : Fin 3) :
    (profileEquiv v 0 chartInternal (chart_count v hv) j).val =
      (profileEquiv u 0 chartInternal (chart_count u hu)
        (switchPerm (switchSide (edge u)) j)).val := by
  rw [switchPerm_eq]
  exact huv.profileEquiv_switch hc 0 chartInternal ⟨2, by decide⟩ (by decide)
    (chart_count u hu) (chart_count v hv) j

theorem trial_planar (huv : Step u v) (hu : edge u % 2 ≠ 0) (hv : edge v % 2 ≠ 0)
    (j : Fin 2) :
    (profileEquiv v 0 planarInternal (planar_count v hv) j).val =
      (profileEquiv u 0 planarInternal (planar_count u hu) j).val :=
  huv.profileEquiv_planar hu 0 planarInternal (planar_count u hu) (planar_count v hv) j

end TrialFlight

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] (j l : Fin 2 ↪ ι)
  (B : Cut (j 0) (l 0)) (d : Axis (j 0) ≃ Axis (l 0))
  (hf : B.frame = transport d)
  (b : Branch (0 : Fin 2) 0) {p : Params (0 : Fin 2)} {H : ι → ℝ} {a : ℝ}

theorem planar_unique (i : Axis (0 : Fin 2)) : i = Trial.planarInternal := by
  apply Subtype.ext
  have hi := i.property
  change i.val = 1
  omega

/-- Differential at the left mark, in the fixed slot numbering. -/
theorem left_modalBlock (hp : p ∈ b.source) (hh : ∀ s, H (j s) = a * p.1.2 s)
    (ha : a ≠ 0) (hc : extendParams j H p ∈ B.left.source)
    (ht : b.time p / a ∈ B.left.window) (v : Coords (j 0)) (i : Axis (j 0)) :
    fderiv ℝ (fun z => B.map 0 ((p.1.1, H), z)) (includeCoords j 0 p.2) v i =
      b.modalBlock j p H a Trial.planarInternal i (v i) :=
  b.fderiv_flight_modalBlock j B.left hp hh ha hc ht Trial.planarInternal planar_unique v i

include hf in
/-- Differential at the right mark after transporting the incoming
variation to the target and the outgoing variation back to the source. -/
theorem right_modalBlock (hp : p ∈ b.source) (hh : ∀ s, H (l s) = a * p.1.2 s)
    (ha : a ≠ 0) (hc : extendParams l H p ∈ B.right.source)
    (ht : b.time p / a ∈ B.right.window) (v : Coords (j 0)) (i : Axis (j 0)) :
    fderiv ℝ (fun z => B.map 2 ((p.1.1, H), z)) (B.frame (includeCoords l 0 p.2)) v i =
      b.modalBlock l p H a Trial.planarInternal (d i) (v i) := by
  have hm : (fun z => B.map 2 ((p.1.1, H), z)) = transform d d B.right (p.1.1, H) := by
    funext z
    change B.frame (B.right.map ((p.1.1, H), B.frame.symm z)) = _
    rw [hf]
    rfl
  rw [hm, hf]
  have he : coordinates d (transport d (includeCoords l 0 p.2)) = includeCoords l 0 p.2 :=
    (coordinates d).apply_symm_apply _
  apply fderiv_transform_block (e := d) (a := (p.1.1, H)) (c := B.right)
    (U := b.modalBlock l p H a Trial.planarInternal)
  · rw [he]
    exact hc
  · rw [he]
    exact b.fderiv_flight_modalBlock l B.right hp hh ha hc ht Trial.planarInternal planar_unique

end Blocks

end Kirchhoff.Cascade.CutFrame
