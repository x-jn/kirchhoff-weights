module

public import Unified.RestoreRoles
public import Kirchhoff.Cascade.ActiveSlots

@[expose] public section

/-!
# Active charts in the physical label subtype

The two coordinate systems used at an event are related by the
actual labels of the physical modes on that edge. The changing mode
can change its slot only at the flight, where every weight is one.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.UniformInverse Damping.Arcs Finset

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

def inputAxis (e : Fin M) (i : c.Time e) : ↥(activeAt e.val) :=
  ⟨c.omitted (c.stamp e i), by rw [omitted,c.mark_stamp]; exact low_mem _ _⟩

def retainActive (e : Fin M) (i : c.Time e) : c.Axis e ↪ ↥(activeAt e.val) :=
  ⟨fun j => ⟨c.label e i j,c.label_active e i j⟩,
    fun _ _ h => kept_injective p c.tag e.val (side i.val) (congrArg (fun l : ↥(activeAt e.val) => l.val) h)⟩

theorem retain_ne_input (e : Fin M) (i : c.Time e) (j : c.Axis e) :
    c.retainActive e i j ≠ c.inputAxis e i :=
  fun h => c.label_ne_low e i j (congrArg Subtype.val h)

theorem retain_active_onto (e : Fin M) (i : c.Time e) {l : ↥(activeAt e.val)}
    (hl : l ≠ c.inputAxis e i) : ∃ j, c.retainActive e i j = l := by
  obtain ⟨j,hj⟩ := c.label_covers e i l.property (fun h => hl (Subtype.ext h))
  exact ⟨j,Subtype.ext hj⟩

theorem retain_same {α : ℝ} (e : Fin M) {i j : c.Time e} (hj : j.val = i.val+1)
    {k : c.Axis e}
    (hw : Profile.weight α (Wiring.external I (c.m.kind e)) i.val k < 1) :
    c.retainActive e i k = c.retainActive e j k := by
  have hi : i.val ≠ 0 := by
    intro hi
    simp [hi,Profile.weight,Profile.distance] at hw
  have hd : side i.val = side j.val := by
    by_cases hp : 0 < i.val
    · simp [side,hp,show 0 < j.val by omega]
    · simp [side,hp,show ¬ 0 < j.val by omega]
  apply Subtype.ext
  change kept p c.tag e.val (side i.val) k = kept p c.tag e.val (side j.val) k
  rw [hd]

def activeChart (z : c.Path) (e : Fin M) (i : c.Time e) :
    Modal.Mark.Chart ↥(activeAt e.val) :=
  fun l => c.chart z (c.stamp e i) l.val

theorem activeChart_eq {z : c.Path} (hz : c.Matches z) (e : Fin M) (i : c.Time e) :
    c.activeChart z e i = ActiveSlots.pad (c.retainActive e i) (z.1 e i) := by
  funext l
  by_cases ho : l = c.inputAxis e i
  · subst l
    rw [ActiveSlots.pad_off]
    · change c.read (c.stamp e i) (low (c.mark (c.stamp e i))) z = 0
      rw [c.read_low]
      rfl
    · rintro ⟨k,hk⟩
      exact c.retain_ne_input e i k hk
  obtain ⟨k,rfl⟩ := c.retain_active_onto e i ho
  rw [ActiveSlots.pad_apply]
  exact c.read_active hz e i k

theorem pad_gap (e : Fin M) (i : c.Time e)
    (x y : c.Axis e → Cascade.Directions.Pair) (j : ↥(activeAt e.val)) :
    ‖ActiveSlots.pad (c.retainActive e i) x j - ActiveSlots.pad (c.retainActive e i) y j‖ ≤
      ‖x-y‖ := by
  rw [← Pi.sub_apply, ← map_sub]
  exact (norm_le_pi_norm _ j).trans_eq (ActiveSlots.norm_pad _ _)

omit [NeZero p] in
theorem passive_union (e : Fin M) : passive M e.val ∪ activeAt e.val = support M := by
  ext l
  rw [mem_union,passive,mem_sdiff]
  exact ⟨fun h => h.elim And.left (fun hl => active_subset e.isLt hl),
    fun h => (Classical.em (l ∈ activeAt e.val)).elim Or.inr
      (fun hl => Or.inl ⟨h,hl⟩)⟩

omit [NeZero p] in
theorem passive_disjoint (e : Fin M) : Disjoint (passive M e.val) (activeAt e.val) :=
  disjoint_left.mpr fun _ hl ha => (mem_sdiff.mp hl).2 ha

theorem chart_on_passive (β : ℝ) (ε : ℕ → ℝ) (z : c.Path) (e : Fin M) (i : c.Time e)
    {l : Label} (hl : l ∈ passive M e.val) :
    c.state β ε z (c.stamp e i) l = c.chart z (c.stamp e i) l :=
  sectionPair_other (fun he => (mem_sdiff.mp hl).2 (he.symm ▸ (c.inputAxis e i).property))

private theorem sum_except (e : Fin M) (i : c.Time e) (f : Label → ℝ) :
    (∑ l ∈ (support M).erase (c.omitted (c.stamp e i)), f l) =
      (∑ l ∈ passive M e.val, f l) +
      ∑ j ∈ univ.erase (c.inputAxis e i), f j.val := by
  let o := c.inputAxis e i
  suffices h : (∑ l ∈ (support M).erase o.val, f l) + f o.val =
      (∑ l ∈ passive M e.val, f l) + (∑ j ∈ univ.erase o, f j.val) + f o.val
    from add_right_cancel h
  rw [sum_erase_add _ _ (active_subset e.isLt o.property),add_assoc,
    sum_erase_add _ (fun j : ↥(activeAt e.val) => f j.val) (mem_univ o),sum_coe_sort]
  exact (sum_sdiff (active_subset e.isLt)).symm

theorem margin_input (β : ℝ) (ε : ℕ → ℝ) (z : c.Path) (e : Fin M) (i : c.Time e) :
    let s := c.stamp e i
    let B := passive M e.val
    let X := mass B (c.posAt β ε z s) 0
    let V := mass B (c.velAt β ε z s) 0
    c.margin β z s = Modal.Mark.margin β (c.energyAt z s) (-X) (-V)
      (c.inputAxis e i) (c.activeChart z e i) := by
  intro s B X V
  have hx : X = ∑ l ∈ B, (c.chart z s l).1 ^ 2 :=
    sum_congr rfl fun _ hl => congrArg (fun y => y.1 ^ 2) (c.chart_on_passive β ε z e i hl)
  have hv : V = ∑ l ∈ B, (c.chart z s l).2 ^ 2 :=
    sum_congr rfl fun _ hl => congrArg (fun y => y.2 ^ 2) (c.chart_on_passive β ε z e i hl)
  rw [hx,hv,margin,available,c.sum_except,c.sum_except]
  simp only [Modal.Mark.margin,potential,activeChart,s,B]
  ring

theorem input_pair (β : ℝ) (ε : ℕ → ℝ) (z : c.Path) (e : Fin M) (i : c.Time e)
    (l : ↥(activeAt e.val)) :
    let s := c.stamp e i
    let B := passive M e.val
    let X := mass B (c.posAt β ε z s) 0
    let V := mass B (c.velAt β ε z s) 0
    let y := sectionLift (c.inputAxis e i) (ε s) β (c.energyAt z s) X V (c.activeChart z e i)
    (y.1 l,y.2 l) = c.state β ε z s l.val := by
  intro s B X V y
  by_cases hl : l = c.inputAxis e i
  · subst l
    change (y.1 (c.inputAxis e i),y.2 (c.inputAxis e i)) = c.state β ε z (c.stamp e i) (c.omitted (c.stamp e i))
    rw [c.state_low,c.margin_input β ε]
    simp [y,sectionLift,orient,Gevrey.EventDiff.lift,Modal.Mark.restore,X,V,B,s]
  have hn : l.val ≠ c.omitted (c.stamp e i) := fun h => hl (Subtype.ext h)
  dsimp only [y]
  rw [sectionLift_parameter,start_other _ _ _ _ hl]
  exact (sectionPair_other hn).symm

end Kirchhoff.Unified.Stage.Restore.Clock
