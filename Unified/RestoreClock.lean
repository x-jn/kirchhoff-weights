module

public import Unified.RestoreLabels
public import Unified.InverseSchedule
public import Unified.InverseCoupled

@[expose] public section

/-!
# Reading the chronological clock of the signed layout

The owner of a step is its source edge. The terminal node of an edge
also has a reading as the initial node of the next edge. Both readings
give the same section, even when their normalized time units differ.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore

open Cascade Cascade.EdgeTypes
open Cascade.UniformInverse (first last)
open Damping.Waits
open Weights.Inverse (Times node)

/-- The arguments of the actual signed layout, including both integer
return counts. No lower bound on a stay is used for reconstruction. -/
structure Clock (σ : Type) (p M : ℕ) where
  tag : ℕ → σ
  short : ℕ → ℝ
  long : ℕ → ℝ
  out : ℕ → ℕ

namespace Clock

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

abbrev m := signedLayout p c.tag M c.short c.long c.out
abbrev center := middle c.short c.long c.out
abbrev N := c.center M
abbrev Time (e : Fin M) := Times c.m e
abbrev Axis (e : Fin M) := S (c.m.kind e)
abbrev Slot := Passive.Slot c.m I
abbrev State := c.m.States S
abbrev Box := SwitchBox c.m I c.N

def stamp (e : Fin M) (i : c.Time e) : ℕ := node c.m e i.val

def label (e : Fin M) (i : c.Time e) (j : c.Axis e) : Label :=
  kept p c.tag e.val (side i.val) j

def slotLabel (b : c.Slot) : Label := kept p c.tag b.edge.val b.future b.pair

theorem slotLabel_eq (b : c.Slot) :
    c.slotLabel b = (b.edge.val / 4 + (!b.future).toNat, Trial.changingLetter b.edge.val) :=
  kept_external p c.tag b.edge.val b.future b.external

theorem slotLabel_intro (b : c.Slot) (hb : b.future = false) :
    (c.slotLabel b).1 = b.edge.val/4 + 1 ∧ introEdge (c.slotLabel b) = b.edge.val := by
  rw [slotLabel, hb]
  exact kept_intro p c.tag _ b.external

theorem slotLabel_remove (b : c.Slot) (hb : b.future = true) :
    (c.slotLabel b).1 = b.edge.val/4 ∧ removeEdge (c.slotLabel b) = b.edge.val := by
  rw [slotLabel, hb]
  exact kept_remove p c.tag _ b.external

theorem label_active (e : Fin M) (i : c.Time e) (j : c.Axis e) :
    c.label e i j ∈ activeAt e.val := kept_active p c.tag _ _ j

theorem label_mem (e : Fin M) (i : c.Time e) (j : c.Axis e) :
    c.label e i j ∈ support M := active_subset e.isLt (c.label_active e i j)

theorem slotLabel_mem (b : c.Slot) : c.slotLabel b ∈ support M :=
  active_subset b.edge.isLt (kept_active p c.tag _ _ b.pair)

theorem side_first (e : Fin M) : side (first (c.m.left e) (c.m.right e)).val = false := by
  simp [side, first]

theorem side_last (e : Fin M) : side (last (c.m.left e) (c.m.right e)).val = true := by
  simp [side, last]

theorem label_time (b : c.Slot) : c.label b.edge b.time b.pair = c.slotLabel b := by
  unfold label slotLabel
  have h : side b.time.val = b.future := by
    rw [Passive.Slot.time]
    cases h : b.future
    · exact c.side_first _
    · exact c.side_last _
  rw [h]

theorem fits : Weights.StageWeight.Fits c.m (edgeSteps c.short c.long c.out) :=
  layout_fits _ _ _ _

omit [NeZero p] in
theorem strict : StrictMono c.center := middle_strictMono _ _ _

omit [NeZero p] in
@[simp] theorem center_zero : c.center 0 = 0 := by simp [center, middle, nodeStart]

theorem center_succ (e : Fin M) :
    c.center (e.val+1) = c.center e.val + (c.m.left e + 1 + c.m.right e) :=
  middle_succ c.short c.long c.out e.val

theorem stamp_eq (e : Fin M) (i : c.Time e) :
    c.stamp e i = c.center e.val + (i.val + (c.m.left e:ℤ)).toNat := by
  rw [stamp, node, c.fits.start_eq]
  rfl

@[simp] theorem stamp_first (e : Fin M) : c.stamp e (first _ _) = c.center e.val := by
  rw [stamp_eq]
  simp [first]

@[simp] theorem stamp_last (e : Fin M) : c.stamp e (last _ _) = c.center (e.val+1) :=
  c.fits.node_last_eq e

theorem stamp_mem (e : Fin M) (i : c.Time e) :
    c.center e.val ≤ c.stamp e i ∧ c.stamp e i ≤ c.center (e.val+1) := by
  rw [stamp_eq, center_succ]
  have := i.property.2
  omega

theorem stamp_le (e : Fin M) (i : c.Time e) : c.stamp e i ≤ c.N :=
  (c.stamp_mem e i).2.trans (c.strict.monotone e.isLt)

theorem inner_le (b : c.Slot) : b.inner ≤ c.N := c.stamp_le b.edge b.time

theorem slot_inner (b : c.Slot) : b.inner = c.center (b.edge.val + b.future.toNat) := by
  change c.stamp b.edge b.time = _
  cases h : b.future <;> simp [Passive.Slot.time, h]

theorem stamp_succ (e : Fin M) {i j : c.Time e} (h : j.val = i.val+1) :
    c.stamp e j = c.stamp e i + 1 := by
  rw [stamp, stamp, h, Weights.Inverse.node_succ _ _ i.property.1]

theorem stamp_injective (e : Fin M) : Function.Injective (c.stamp e) := by
  intro i j h
  rw [stamp_eq, stamp_eq] at h
  have := i.property.1
  have := j.property.1
  apply Subtype.ext
  omega

theorem ordered {e f : Fin M} (hef : e.val < f.val) (i : c.Time e) (j : c.Time f) :
    c.stamp e i ≤ c.stamp f j :=
  (c.stamp_mem e i).2.trans ((c.strict.monotone hef).trans (c.stamp_mem f j).1)

theorem adjacent {e f : Fin M} {i : c.Time e} {j : c.Time f} (hef : e.val < f.val)
    (hs : c.stamp e i = c.stamp f j) :
    f.val = e.val+1 ∧ i = last _ _ ∧ j = first _ _ := by
  have h := (c.stamp_mem e i).2
  have h' := (c.stamp_mem f j).1
  have he : c.center (e.val+1) = c.center f.val :=
    le_antisymm (c.strict.monotone hef) (by omega)
  refine ⟨c.strict.injective he.symm, c.stamp_injective e ?_, c.stamp_injective f ?_⟩
  · rw [stamp_last]
    omega
  · rw [stamp_first]
    omega

theorem stamp_lt {e : Fin M} {i j : c.Time e} (h : j.val = i.val+1) :
    c.stamp e i < c.center (e.val+1) := by
  have hh := (c.stamp_mem e j).2
  rwa [c.stamp_succ e h] at hh

omit [NeZero p] in
theorem lengths_pos (k : ℕ) : 0 < edgeSteps c.short c.long c.out k := by
  unfold edgeSteps
  omega

omit [NeZero p] in
def owner (s : ℕ) : ℕ := generation _ c.lengths_pos s

omit [NeZero p] in
def mark (s : ℕ) : ℕ :=
  if s ≤ c.center (c.owner s) + c.out (c.owner s) then c.owner s else c.owner s + 1

omit [NeZero p] in
theorem owner_mem (s : ℕ) :
    c.center (c.owner s) ≤ s ∧ s < c.center (c.owner s + 1) :=
  Finset.mem_Ico.mp (generation_mem c.lengths_pos s)

omit [NeZero p] in
theorem owner_eq {s k : ℕ} (hs : c.center k ≤ s) (ht : s < c.center (k+1)) :
    c.owner s = k := generation_eq c.lengths_pos hs ht

omit [NeZero p] in
theorem mark_center (k : ℕ) : c.mark (c.center k) = k := by
  rw [mark, c.owner_eq le_rfl (middle_strictMono _ _ _ (Nat.lt_succ_self k)),
    ite_eq_left (Nat.le_add_right _ _)]

theorem mark_stamp (e : Fin M) (i : c.Time e) :
    c.mark (c.stamp e i) = e.val + (side i.val).toNat := by
  obtain ⟨hl,hu⟩ := c.stamp_mem e i
  rcases hu.eq_or_lt with he|ht
  · have hi := c.stamp_injective e (he.trans (c.stamp_last e).symm)
    rw [he, mark_center, hi, side_last]
    rfl
  rw [mark, c.owner_eq hl ht, stamp_eq]
  change (if _ ≤ c.center e.val + c.m.left e then _ else _) = _
  have := i.property.1
  by_cases h : 0 < i.val
  · rw [ite_eq_right (by omega)]
    simp [side,h]
  · rw [ite_eq_left (by omega)]
    simp [side,h]

theorem label_ne_low (e : Fin M) (i : c.Time e) (j : c.Axis e) :
    c.label e i j ≠ low (c.mark (c.stamp e i)) := by
  rw [mark_stamp]
  exact kept_ne_low p c.tag _ _ j

theorem label_covers (e : Fin M) (i : c.Time e) {l : Label}
    (ha : l ∈ activeAt e.val) (hn : l ≠ low (c.mark (c.stamp e i))) :
    ∃ j, c.label e i j = l := by
  rw [mark_stamp] at hn
  exact kept_covers p c.tag _ _ ha hn

theorem locate {s : ℕ} (hs : s < c.N) :
    ∃ (e : Fin M) (i j : c.Time e), c.stamp e i = s ∧ j.val = i.val + 1 := by
  have hm : c.owner s < M := c.strict.lt_iff_lt.mp ((c.owner_mem s).1.trans_lt hs)
  let e : Fin M := ⟨c.owner s, hm⟩
  have h₀ : c.center e.val ≤ s := (c.owner_mem s).1
  have h₁ : s < c.center (e.val+1) := (c.owner_mem s).2
  rw [center_succ] at h₁
  let k : ℤ := s - (c.center e.val : ℤ) - (c.m.left e : ℤ)
  have hl : -(c.m.left e : ℤ) ≤ k := by unfold k; omega
  have hu : k ≤ (c.m.right e : ℤ) := by unfold k; omega
  refine ⟨e, ⟨k,hl,by omega⟩, ⟨k+1,by omega,by omega⟩, ?_, rfl⟩
  rw [stamp_eq]
  dsimp only [k]
  omega

theorem low_mem_of_step {s : ℕ} (hs : s < c.N) :
    low (c.mark s) ∈ support M ∧ low (c.mark (s+1)) ∈ support M := by
  obtain ⟨e,i,j,rfl,h⟩ := c.locate hs
  rw [← c.stamp_succ e h, mark_stamp, mark_stamp]
  exact ⟨active_subset e.isLt (low_mem ..), active_subset e.isLt (low_mem ..)⟩

end Clock
end Kirchhoff.Unified.Stage.Restore

/-!
# Coverage of the passive sides

Every label outside the active system of a step lies on a single
passive side throughout that step. An intersection with an active
reading can only occur at the anchor of the passive side.
-/

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes
open Cascade.UniformInverse (first last)

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

theorem past_slot {l : Label} (hl : l ∈ support M) (hp : 0 < l.1) :
    ∃ b : c.Slot, b.future = false ∧ c.slotLabel b = l := by
  let e : Fin M := ⟨introEdge l, mem_support.mp hl⟩
  have hn : l ∉ supportAt e.val := (first_external hp).1
  have ha : l ∈ activeAt e.val := (mem_active_iff ..).mpr ⟨le_rfl,intro_le_remove _⟩
  obtain ⟨j,hj⟩ := kept_covers p c.tag e.val false ha
    (fun h => hn (h.symm ▸ low_support _))
  have he : j ≠ I _ := by
    intro h
    subst j
    rw [kept_internal] at hj
    exact hn (hj ▸ high_support _)
  exact ⟨⟨e,j,he,false⟩,rfl,hj⟩

theorem future_slot {l : Label} (hl : removeEdge l < M) :
    ∃ b : c.Slot, b.future = true ∧ c.slotLabel b = l := by
  let e : Fin M := ⟨removeEdge l, hl⟩
  have hn : l ∉ supportAt (e.val+1) := (last_external l).2
  have ha : l ∈ activeAt e.val := (mem_active_iff ..).mpr ⟨intro_le_remove _,le_rfl⟩
  obtain ⟨j,hj⟩ := kept_covers p c.tag e.val true ha
    (fun h => hn (h.symm ▸ low_support _))
  have he : j ≠ I _ := by
    intro h
    subst j
    rw [kept_internal] at hj
    exact hn (hj ▸ high_support _)
  exact ⟨⟨e,j,he,true⟩,rfl,hj⟩

theorem past_inner (b : c.Slot) (hb : b.future = false) :
    b.inner = c.center (introEdge (c.slotLabel b)) := by
  rw [c.slot_inner, hb, (c.slotLabel_intro b hb).2]
  rfl

theorem future_inner (b : c.Slot) (hb : b.future = true) :
    b.inner = c.center (removeEdge (c.slotLabel b) + 1) := by
  rw [c.slot_inner, hb, (c.slotLabel_remove b hb).2]
  rfl

theorem index_past (b : c.Slot) (hb : b.future = false) (u : b.Local c.N) :
    b.index u ≤ b.inner := by simpa only [hb, Bool.false_eq_true, ite_false] using b.index_mem u

theorem index_future (b : c.Slot) (hb : b.future = true) (u : b.Local c.N) :
    b.inner ≤ b.index u := by simpa only [hb, ite_true] using b.index_mem u

theorem passive_step {l : Label} (hl : l ∈ support M)
    (e : Fin M) (i j : c.Time e) (h : j.val = i.val + 1) (ha : l ∉ activeAt e.val) :
    ∃ (b : c.Slot) (u v : b.Local c.N),
      c.slotLabel b = l ∧ b.index u = c.stamp e i ∧ b.index v = c.stamp e j := by
  rw [mem_active_iff] at ha
  by_cases he : e.val < introEdge l
  · have hp : 0 < l.1 := by unfold introEdge at he; omega
    obtain ⟨b,hb,hbl⟩ := c.past_slot hl hp
    have hj : c.stamp e j ≤ b.inner := by
      rw [c.past_inner b hb, hbl]
      exact (c.stamp_mem e j).2.trans (c.strict.monotone he)
    have hi : c.stamp e i ≤ b.inner := by
      rw [c.stamp_succ e h] at hj
      omega
    obtain ⟨u,hu⟩ := b.index_surjective (c.stamp_le e i) (by simpa [hb] using hi)
    obtain ⟨v,hv⟩ := b.index_surjective (c.stamp_le e j) (by simpa [hb] using hj)
    exact ⟨b,u,v,hbl,hu,hv⟩
  · have hf : removeEdge l < e.val := by omega
    obtain ⟨b,hb,hbl⟩ := c.future_slot (hf.trans e.isLt)
    have hi : b.inner ≤ c.stamp e i := by
      rw [c.future_inner b hb, hbl]
      exact (c.strict.monotone hf).trans (c.stamp_mem e i).1
    have hj : b.inner ≤ c.stamp e j := by
      rw [c.stamp_succ e h]
      omega
    obtain ⟨u,hu⟩ := b.index_surjective (c.stamp_le e i) (by simpa [hb] using hi)
    obtain ⟨v,hv⟩ := b.index_surjective (c.stamp_le e j) (by simpa [hb] using hj)
    exact ⟨b,u,v,hbl,hu,hv⟩

theorem index_injective (b : c.Slot) :
    Function.Injective (fun u : b.Local c.N => b.index u) := by
  intro u v h
  have hinj (d : Bool) (n a i j : ℕ)
      (hi : i < (if d then n-a else a)+1) (hj : j < (if d then n-a else a)+1)
      (he : (if d then a+i else a-i) = (if d then a+j else a-j)) : i = j := by
    cases d <;> simp at hi hj he <;> omega
  exact Fin.ext (hinj b.future c.N b.inner u.val v.val u.isLt v.isLt h)

theorem anchor_only {e : Fin M} {i : c.Time e} {b : c.Slot} {u : b.Local c.N}
    (hs : c.stamp e i = b.index u) (ha : c.slotLabel b ∈ activeAt e.val) :
    u = b.bound c.N := by
  rw [mem_active_iff] at ha
  apply c.index_injective b
  change b.index u = b.index (b.bound c.N)
  rw [Passive.Slot.index_bound]
  cases hb : b.future
  · apply le_antisymm (c.index_past b hb u)
    rw [c.past_inner b hb, ← hs]
    exact (c.strict.monotone ha.1).trans (c.stamp_mem e i).1
  · apply le_antisymm _ (c.index_future b hb u)
    rw [c.future_inner b hb, ← hs]
    exact (c.stamp_mem e i).2.trans (c.strict.monotone (Nat.succ_le_succ ha.2))

theorem slot_unique {b b' : c.Slot}
    (hl : c.slotLabel b = c.slotLabel b') (hf : b.future = b'.future) : b = b' := by
  have he : b.edge = b'.edge := by
    apply Fin.ext
    cases hb : b.future
    · rw [← (c.slotLabel_intro b hb).2, hl, (c.slotLabel_intro b' (hf.symm.trans hb)).2]
    · rw [← (c.slotLabel_remove b hb).2, hl, (c.slotLabel_remove b' (hf.symm.trans hb)).2]
  obtain ⟨e,j,hj,d⟩ := b
  obtain ⟨e',j',hj',d'⟩ := b'
  change e = e' at he
  change d = d' at hf
  subst e' d'
  have hh : j = j' := kept_injective p c.tag e.val d hl
  subst j'
  rfl

theorem slot_disjoint {b b' : c.Slot} {u : b.Local c.N} {v : b'.Local c.N}
    (hl : c.slotLabel b = c.slotLabel b') (hb : b.future = false) (hb' : b'.future = true) :
    b.index u < b'.index v := by
  refine (c.index_past b hb u).trans_lt (lt_of_lt_of_le ?_ (c.index_future b' hb' v))
  rw [c.past_inner b hb, c.future_inner b' hb', hl]
  exact c.strict (Nat.lt_succ_of_le (intro_le_remove _))

theorem slot_agree {b b' : c.Slot} {u : b.Local c.N} {v : b'.Local c.N}
    (hl : c.slotLabel b = c.slotLabel b') (hs : b.index u = b'.index v) : b = b' := by
  apply c.slot_unique hl
  cases hb : b.future <;> cases hb' : b'.future
  · rfl
  · exact (hs.not_lt (c.slot_disjoint hl hb hb')).elim
  · exact (hs.symm.not_lt (c.slot_disjoint hl.symm hb' hb)).elim
  · rfl

end Kirchhoff.Unified.Stage.Restore.Clock

/-!
# A common section chart on every trial

Only the active join and the passive anchors matter here. The readout
is a continuous linear projection, chosen before the trial is known.
The two descriptions of an external endpoint and both readings of a
shared high pair agree before any fixed point argument.
-/

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes
open Cascade.UniformInverse (first last)
open Cascade.Directions (Pair)
open Weights.Inverse (Joined)

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

abbrev Path := Weights.Inverse.Path c.m S (fun b : c.Slot => b.Local c.N) c.N

def Matches (x : c.Path) : Prop :=
  Joined c.m I x.1 ∧ ∀ b : c.Slot, b.active x.1 = x.2.1 b (b.bound c.N)

theorem matches_box {B : c.Box} (ha : B.Anchored) (t : B.box) : c.Matches t.val := by
  refine ⟨t.property.2.1, fun b => ?_⟩
  have h := t.property.2.2.1.2.2 b
  rwa [ha.1 b, ha.2 b] at h

theorem join_agree {x : c.Path} (hx : c.Matches x) {e f : Fin M}
    (hef : f.val = e.val+1) {j : c.Axis e} {k : c.Axis f}
    (hl : c.label e (last _ _) j = c.label f (first _ _) k) :
    x.1 e (last _ _) j = x.1 f (first _ _) k := by
  have hj : j = I _ := by
    by_contra hn
    have h := (kept_remove p c.tag e.val hn).2
    have ht := ((mem_active_iff ..).mp (c.label_active f (first _ _) k)).2
    rw [← hl, label, side_last] at ht
    omega
  have hk : k = I _ := by
    by_contra hn
    have h := (kept_intro p c.tag f.val hn).2
    have ht := ((mem_active_iff ..).mp (c.label_active e (last _ _) j)).1
    rw [hl, label, side_first] at ht
    omega
  subst j k
  exact hx.1 e f hef

theorem active_agree {x : c.Path} (hx : c.Matches x) {e f : Fin M}
    {i : c.Time e} {j : c.Time f} {a : c.Axis e} {b : c.Axis f}
    (hs : c.stamp e i = c.stamp f j) (hl : c.label e i a = c.label f j b) :
    x.1 e i a = x.1 f j b := by
  rcases lt_trichotomy e.val f.val with h|h|h
  · obtain ⟨he,rfl,rfl⟩ := c.adjacent h hs
    exact c.join_agree hx he hl
  · obtain rfl := Fin.ext h
    obtain rfl := c.stamp_injective e hs
    have he : a = b := kept_injective p c.tag e.val (side i.val) hl
    rw [he]
  · obtain ⟨he,rfl,rfl⟩ := c.adjacent h hs.symm
    exact (c.join_agree hx he hl.symm).symm

theorem cross_agree {x : c.Path} (hx : c.Matches x) {e : Fin M}
    {i : c.Time e} {j : c.Axis e} {b : c.Slot} {u : b.Local c.N}
    (hs : c.stamp e i = b.index u) (hl : c.label e i j = c.slotLabel b) :
    x.1 e i j = x.2.1 b u := by
  have hu := c.anchor_only hs (hl ▸ c.label_active e i j)
  subst u
  rw [Passive.Slot.index_bound] at hs
  exact (c.active_agree hx (j := b.time) hs (hl.trans (c.label_time b).symm)).trans (hx.2 b)

inductive Entry where
  | active (e : Fin M) (i : c.Time e) (j : c.Axis e)
  | passive (b : c.Slot) (u : b.Local c.N)

namespace Entry
variable {c}

def date : c.Entry → ℕ
  | .active e i _ => c.stamp e i
  | .passive b u => b.index u

def key : c.Entry → Label
  | .active e i j => c.label e i j
  | .passive b _ => c.slotLabel b

def get : c.Entry → c.Path →L[ℝ] Pair
  | .active e i j =>
    { toFun := fun x => x.1 e i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_apply e).comp continuous_fst)) }
  | .passive b u =>
    { toFun := fun x => x.2.1 b u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply u).comp ((continuous_apply b).comp continuous_snd.fst) }

theorem agree {x : c.Path} (hx : c.Matches x) {a b : c.Entry}
    (hs : a.date = b.date) (hl : a.key = b.key) : a.get x = b.get x := by
  cases a with
  | active e i j =>
    cases b with
    | active f k l =>
      exact c.active_agree hx (e := e) (f := f) (i := i) (j := k) (a := j) (b := l) hs hl
    | passive t u => exact c.cross_agree hx (e := e) (i := i) (j := j) (b := t) (u := u) hs hl
  | passive t u =>
    cases b with
    | active e i j =>
      exact (c.cross_agree hx (e := e) (i := i) (j := j) (b := t) (u := u) hs.symm hl.symm).symm
    | passive r v =>
      have he := c.slot_agree (b := t) (b' := r) (u := u) (v := v) hl hs
      subst r
      have hu : u = v := c.index_injective t hs
      subst v
      rfl

end Entry

open scoped Classical in
def read (s : ℕ) (l : Label) : c.Path →L[ℝ] Pair :=
  if h : ∃ a : c.Entry, a.date = s ∧ a.key = l then h.choose.get else 0

theorem read_eq {x : c.Path} (hx : c.Matches x) (a : c.Entry) :
    c.read a.date a.key x = a.get x := by
  have h : ∃ b : c.Entry, b.date = a.date ∧ b.key = a.key := ⟨a,rfl,rfl⟩
  rw [read, dite_eq_left h]
  exact Entry.agree hx h.choose_spec.1 h.choose_spec.2

theorem read_active {x : c.Path} (hx : c.Matches x)
    (e : Fin M) (i : c.Time e) (j : c.Axis e) :
    c.read (c.stamp e i) (c.label e i j) x = x.1 e i j :=
  c.read_eq hx (.active e i j)

theorem read_passive {x : c.Path} (hx : c.Matches x) (b : c.Slot) (u : b.Local c.N) :
    c.read (b.index u) (c.slotLabel b) x = x.2.1 b u :=
  c.read_eq hx (.passive b u)

end Kirchhoff.Unified.Stage.Restore.Clock

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

/-- A passive entry can never be the omitted pair. This includes the
anchor at a shared mark, and the two global ends. -/
theorem slot_ne_low (b : c.Slot) (u : b.Local c.N) :
    c.slotLabel b ≠ low (c.mark (b.index u)) := by
  intro he
  have hmem : c.slotLabel b ∈ supportAt (c.mark (b.index u)) := he.symm ▸ low_support _
  rw [mem_support_iff] at hmem
  have hmono : Monotone c.mark := by
    intro i j hij
    rcases (Damping.Waits.generation_mono c.lengths_pos hij).eq_or_lt with h|h
    · change c.owner i = c.owner j at h
      rw [mark, mark, h]
      split_ifs <;> omega
    · change c.owner i < c.owner j at h
      rw [mark, mark]
      split_ifs <;> omega
  cases hb : b.future
  · have h := hmono (c.index_past b hb u)
    rw [c.past_inner b hb, c.mark_center] at h
    have hpos := (c.slotLabel_intro b hb).1
    omega
  · have h := hmono (c.index_future b hb u)
    rw [c.future_inner b hb, c.mark_center] at h
    omega

theorem read_low (s : ℕ) : c.read s (low (c.mark s)) = 0 := by
  have hn : ¬∃ a : c.Entry, a.date = s ∧ a.key = low (c.mark s) := by
    rintro ⟨a,rfl,h⟩
    cases a with
    | active e i j => exact c.label_ne_low e i j h
    | passive b u => exact c.slot_ne_low b u h
  rw [read,dite_eq_right hn]

theorem read_off (s : ℕ) {l : Label} (hl : l ∉ support M) : c.read s l = 0 := by
  have hn : ¬∃ a : c.Entry, a.date = s ∧ a.key = l := by
    rintro ⟨a,_,rfl⟩
    cases a with
    | active e i j => exact hl (c.label_mem e i j)
    | passive b u => exact hl (c.slotLabel_mem b)
  rw [read,dite_eq_right hn]

end Kirchhoff.Unified.Stage.Restore.Clock
