module

public import Unified.RestoreSteps
public import Unified.RestoreInput
public import Damping.ArcsUniform
public import Damping.SparseBox
public import Damping.TransferWeights

@[expose] public section

/-!
# Physical hypotheses for the comparison with a reference arc

The cost of a passive mode is its own frequency scale even for a
clock far below its generation. The fourth initial moment is uniform
in the support and controls every trial and every endpoint.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore

open Cascade Damping.Arcs Damping.Waits Damping.Transfer.Modal
open Damping.Sparse Filter Finset

abbrev dragOf (β : ℝ) (ω : Label → ℝ) (γ : ℝ → ℝ) :=
  fun l => Real.sqrt β * γ (ω l)

abbrev arcWeight (a R : ℝ) (n : ℕ) :=
  Damping.Transfer.Modal.weight a R (Prod.fst : Label → ℕ) (activeAt n)

abbrev arcCost (a R : ℝ) (n : ℕ) :=
  Damping.Transfer.Modal.cost a R (Prod.fst : Label → ℕ) (activeAt n)

variable {a R β A L C T ψ E : ℝ} {U S H : ℕ → ℝ} {ω η : Label → ℝ}
    {γ : ℝ → ℝ} {M n : ℕ} {x v : Label → ℝ → ℝ}

theorem physical_band (h : FrequencyBox a R β A L C ω γ U S H)
    (hn : n < M)
    (hx : Bounded (activeAt n) β C T 0 0 η 0 x v)
    (ha : ∀ l ∈ activeAt n, |relative a R (n/4) ω l - η l| ≤ err U R a (n/4)) :
    Band (passive M n) (activeAt n) β C T (err U R a (n/4))
      (arcWeight a R n) (arcCost a R n) (relative a R (n/4) ω)
      (decay a R β (n/4) ω γ) η := by
  let e : Fin M := ⟨n,hn⟩
  have hu : passive M n ∪ activeAt n = support M := Clock.passive_union e
  have hb := h.boxes M n
  refine ⟨Clock.passive_disjoint e,?_,?_,?_,fun l hl => cost_active hl _ _ _,
    fun l hl => ite_eq_left hl,?_,ha,?_,?_,?_⟩
  · rw [active_card]; split <;> decide
  · rw [hu]
    exact hb.window hx.time
  · rw [hu]
    exact hb.difference
  · intro l hl
    rw [arcWeight,Damping.Transfer.Modal.weight,ite_eq_right (mem_sdiff.mp hl).2]
    exact one_le_pow₀ (hb.unit _)
  · intro l hl
    exact hb.passive (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2
  · intro l hl
    simpa using hx.freq l hl
  · intro l hl
    simpa using hx.square l hl

/-- The fourth moment uses only the passive labels, with no cardinality
factor depending on the number of generations in the stage. -/
def Fourth (a R α ψ : ℝ) (S : ℕ → ℝ) : Prop :=
  ∀ (B : Finset Label) (x v : Label → ℝ → ℝ), Bootstrap.PassiveSmall B Prod.fst α S x v 0 →
    Bootstrap.PhaseMoment B Prod.fst a R 4 x v 0 ≤ ψ^2

theorem fourth_eventually {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} {α : ℝ}
    (h : Stage.Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hψ : 0 < ψ) :
    ∀ᶠ R in atTop, Fourth a R α ψ (𝒮 R) := by
  filter_upwards [Bootstrap.moments (ι := Label) h hα 4 (sq_pos_of_pos hψ)] with R hR
  exact fun B x v hs => hR B Prod.fst x v 0 hs

theorem Fourth.input {α : ℝ} (h : Fourth a R α ψ S)
    (hs : Bootstrap.PassiveSmall (passive M n) Prod.fst α S x v 0) :
    inputFourth (passive M n) (arcWeight a R n) x v ≤ ψ^2 := by
  refine le_trans (le_of_eq ?_) (h _ x v hs)
  unfold inputFourth quadratic Bootstrap.PhaseMoment
  apply sum_congr rfl
  intro l hl
  have hi : arcWeight a R n l = Damping.Waits.freq R a l.1 ^ 2 :=
    ite_eq_right (mem_sdiff.mp hl).2
  change arcWeight a R n l ^ 2 * (x l 0 ^ 2 + v l 0 ^ 2) =
    Damping.Waits.freq R a l.1 ^ 4 * (x l 0 ^ 2 + v l 0 ^ 2)
  rw [hi,← pow_mul]

namespace Clock

variable {σ : Type} {p : ℕ} [NeZero p] {c : Clock σ p M}
    {α : ℝ} {z : c.Path}

theorem near_input (h : Fourth a R α ψ c.short)
    (hz : c.Matches z) (hs : c.Small α z) (β : ℝ) (ε : ℕ → ℝ)
    (e : Fin M) (i : c.Time e) (x : c.Axis e → Cascade.Directions.Pair)
    (hr : err U R a (e.val/4) ≤ ψ) (he : |c.energyAt z (c.stamp e i) - E| ≤ ψ)
    (hx : ‖z.1 e i - x‖ ≤ ψ) :
    Near (passive M e.val) (activeAt e.val) (arcWeight a R e.val)
      (c.posAt β ε z (c.stamp e i)) (c.velAt β ε z (c.stamp e i))
      E (c.energyAt z (c.stamp e i)) (err U R a (e.val/4)) ψ (c.inputAxis e i)
      (c.activeChart z e i) (ActiveSlots.pad (c.retainActive e i) x) := by
  refine ⟨hr,he,h.input (c.passive_small β ε hz hs e i),?_⟩
  intro l _
  rw [c.activeChart_eq hz]
  exact (c.pad_gap e i _ _ l).trans hx

end Clock
end Kirchhoff.Unified.Stage.Restore

/-!
# A pair of actual and ideal stopped solutions at a physical input

The active chart is embedded in physical labels. The two energies in
the launch problem are independent, and only the actual trajectory
is used in the matching equations.
-/

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Arcs Finset

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {a R β C r E D S : ℝ} {ω δ W η : Label → ℝ} {ε T τ u m : ℕ → ℝ}
    {e : Fin M} {i j : c.Time e} {z : c.Path}
    {x v y w : Label → ℝ → ℝ}

/-- The step taken on the same support, with the actual frequency
and drag measured in units of its edge. -/
abbrev stoppedInput (c : Clock σ p M) (a R β C E r : ℝ)
    (ω δ W η : Label → ℝ) (ε T τ u m : ℕ → ℝ) (z : c.Path)
    (e : Fin M) (i j : c.Time e) (x v y w : Label → ℝ → ℝ) (D S : ℝ) :=
  let s := c.stamp e i
  StoppedAt (passive M e.val) (activeAt e.val) β C (T s) r E (c.energyAt z s)
    (ε s) (τ s) (u s) (ε (s+1)) (m s) W
    (fun l => ω l / c.unit a R s) (c.drag a R δ s) η
    (c.posAt β ε z s) (c.velAt β ε z s) x v y w
    (c.inputAxis e i) (c.inputAxis e j) (c.activeChart z e i) D S

theorem segment_of_stopped (hj : j.val = i.val + 1)
    (h : c.stoppedInput a R β C E r ω δ W η ε T τ u m z e i j x v y w D S) :
    c.Segment a R β ω δ ε T τ u m z (c.stamp e i) x v D := by
  refine ⟨?_,?_,?_⟩
  · have hs := h.actual.sol
    rw [passive_union] at hs
    exact hs
  · intro l hl
    by_cases ha : l ∈ activeAt e.val
    · let l' : ↥(activeAt e.val) := ⟨l,ha⟩
      have hx := congrArg (fun p : Modal.State ↥(activeAt e.val) => (p.1 l',p.2 l')) h.lift
      exact hx.trans (c.input_pair β ε z e i l')
    · obtain ⟨hx,hv⟩ := h.fixed l (mem_sdiff.mpr ⟨hl,ha⟩)
      exact Prod.ext hx hv
  · have hstop := h.hit
    have ho : (c.inputAxis e j).val = c.omitted (c.stamp e i + 1) :=
      congrArg c.omitted (c.stamp_succ e hj)
    rw [ho] at hstop
    exact hstop

variable {ψ b : ℝ} {L : Label → ℝ} {f g : Label → ℝ → ℝ}
    {ξ : Modal.Mark.Chart ↥(activeAt e.val)}

/-- Produces the physical and ideal segments together, preserving the
same input chart, branch and observation window. -/
theorem stop_near (hj : j.val = i.val + 1)
    (hb : Band (passive M e.val) (activeAt e.val) β C (T (c.stamp e i)) r W L
      (fun l => ω l / c.unit a R (c.stamp e i)) (c.drag a R δ (c.stamp e i)) η)
    (hn : Near (passive M e.val) (activeAt e.val) W
      (c.posAt β ε z (c.stamp e i)) (c.velAt β ε z (c.stamp e i))
      E (c.energyAt z (c.stamp e i)) r ψ (c.inputAxis e i) (c.activeChart z e i) ξ)
    (hε : |ε (c.stamp e i)| = 1) (hE : 0 ≤ E) (hbase : 0 < b)
    (hr : Radius β E b C (T (c.stamp e i)) (u (c.stamp e i)) (m (c.stamp e i)) ψ)
    (h₀ : Reference (activeAt e.val) β C (T (c.stamp e i)) E (ε (c.stamp e i)) b
      (τ (c.stamp e i)) (u (c.stamp e i)) (ε (c.stamp e i + 1)) (m (c.stamp e i))
      η f g (c.inputAxis e i) (c.inputAxis e j) ξ) :
    ∃ x v D, c.Segment a R β ω δ ε T τ u m z (c.stamp e i) x v D ∧
      0 < c.margin β z (c.stamp e i) ∧ ∃ y w S,
      c.stoppedInput a R β C E r ω δ W η ε T τ u m z e i j x v y w D S ∧
      energy (support M) β x v 0 = c.energyAt z (c.stamp e i) ∧
      energy (activeAt e.val) β y w 0 = E ∧
      ∀ l ∉ support M, x l = 0 ∧ v l = 0 := by
  obtain ⟨x,v,y,w,D,S,h,he,hi,hx,_⟩ := hn.stop hb hε hE hbase hr h₀
  rw [passive_union] at he hx
  refine ⟨x,v,D,segment_of_stopped hj h,?_,y,w,S,h,he,hi,hx⟩
  have hs := hn.slice hb hε hE hbase hr
  have hm := h₀.near hb hs (hn.room hb hr)
    (fun l hl => (hn.active l hl).trans (by linarith only [hr.pos]))
  rw [c.margin_input β ε]
  exact hs.positive hb hm

end Kirchhoff.Unified.Stage.Restore.Clock

/-!
# Chronological passage from the nominal ideal arcs

The nominal arcs use fixed energy E. Every trial is launched using
its own total energy and passive input. The ideal companion retains
its original normalized frequency and the trial's active chart.
-/

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Arcs Damping.Waits Damping.Sparse
open Damping.Transfer.Modal (relative decay)

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

def Nominal (β E b C : ℝ) (η : ℕ → Label → ℝ) (ε T τ u m : ℕ → ℝ)
    (Y₀ : c.State) : Prop :=
  ∀ e (i j : c.Time e), j.val = i.val+1 →
    let s := c.stamp e i
    ∃ f g, Reference (activeAt e.val) β C (T s) E (ε s) b
      (τ s) (u s) (ε (s+1)) (m s) (η e.val) f g (c.inputAxis e i)
      (c.inputAxis e j) (ActiveSlots.pad (c.retainActive e i) (Y₀ e i))

def Companion (a R β C E : ℝ) (ω δ : Label → ℝ) (η : ℕ → Label → ℝ)
    (U ε T τ u m : ℕ → ℝ) (z : c.Path) (e : Fin M) (i j : c.Time e)
    (x v : Label → ℝ → ℝ) (D : ℝ) : Prop :=
  0 < c.margin β z (c.stamp e i) ∧ ∃ y w S,
    c.stoppedInput a R β C E (err U R a (e.val/4)) ω δ (arcWeight a R e.val)
      (η e.val) ε T τ u m z e i j x v y w D S ∧
    energy (support M) β x v 0 = c.energyAt z (c.stamp e i) ∧
    energy (activeAt e.val) β y w 0 = E ∧
    ∀ l ∉ support M, x l = 0 ∧ v l = 0

variable {c} {a R α β A L C E b ψ : ℝ} {ω δ : Label → ℝ}
    {γ : ℝ → ℝ} {η : ℕ → Label → ℝ} {U ε T τ u m : ℕ → ℝ}
    {X : Type*} {z : X → c.Path} {Y : X → Run} {Y₀ : c.State}

/-- The physical passage together with the ideal comparison available
at each actual stop. -/
structure Paired (c : Clock σ p M) (a R β C E : ℝ)
    (ω δ : Label → ℝ) (η : ℕ → Label → ℝ)
    (U ε T τ u m : ℕ → ℝ) (z : X → c.Path) (Y : X → Run) : Prop
    extends c.Passage a R β ω δ ε T τ u m z Y where
  local_stop : ∀ t e (i j : c.Time e), j.val = i.val+1 →
    c.Companion a R β C E ω δ η U ε T τ u m (z t) e i j
      ((Y t).x (c.stamp e i)) ((Y t).v (c.stamp e i)) ((Y t).D (c.stamp e i))

theorem Paired.margin (h : c.Paired a R β C E ω δ η U ε T τ u m z Y)
    (t : X) (s : ℕ) (hs : s < c.N) : 0 < c.margin β (z t) s := by
  obtain ⟨e,i,j,rfl,hj⟩ := c.locate hs
  exact (h.local_stop t e i j hj).1

theorem Paired.off (h : c.Paired a R β C E ω δ η U ε T τ u m z Y)
    (t : X) (s : ℕ) (hs : s < c.N) (l : Label) (hl : l ∉ support M) :
    (Y t).x s l = 0 ∧ (Y t).v s l = 0 := by
  obtain ⟨e,i,j,rfl,hj⟩ := c.locate hs
  obtain ⟨_,_,_,_,_,_,_,hoff⟩ := h.local_stop t e i j hj
  exact hoff l hl

theorem Paired.control (h : c.Paired a R β C E ω δ η U ε T τ u m z Y)
    (t : X) (e : Fin M) {i j : c.Time e} (hj : j.val = i.val+1) :
    let s := c.stamp e i
    Bounded (support M) β C (T s) (err U R a (e.val/4)) (arcWeight a R e.val)
      (fun l => ω l / c.unit a R s) (c.drag a R δ s) ((Y t).x s) ((Y t).v s) := by
  obtain ⟨_,_,_,_,hstop,_⟩ := h.local_stop t e i j hj
  have ha := hstop.actual
  rw [passive_union] at ha
  exact ha

theorem Paired.windows
    (h : c.Paired a R β C E ω (dragOf β ω γ) η U ε T τ u m z Y)
    (hf : FrequencyBox a R β A L C ω γ U c.short c.long) :
    c.Windows a R β ω (dragOf β ω γ) T Y := by
  intro s hs
  obtain ⟨e,i,j,rfl,hj⟩ := c.locate hs
  refine ⟨C,err U R a (e.val/4),arcWeight a R e.val,arcCost a R e.val,
    ?_,fun t => h.control t e hj⟩
  unfold drag
  rw [c.unit_edge a R e hj]
  exact (hf.boxes M e.val).difference

theorem Nominal.paired
    (h : c.Nominal β E b C η ε T τ u m Y₀)
    (hf : FrequencyBox a R β A L C ω γ U c.short c.long)
    (h₄ : Fourth a R α ψ c.short)
    (ha : ∀ n l, l ∈ activeAt n → |relative a R (n/4) ω l - η n l| ≤ err U R a (n/4))
    (hε : ∀ s < c.N, |ε s| = 1) (hE : 0 ≤ E) (hb : 0 < b)
    (hrad : ∀ s < c.N, Radius β E b C (T s) (u s) (m s) ψ)
    (hψ : total a R U c.long ≤ ψ)
    (hz : ∀ t, c.Matches (z t)) (hs : ∀ t, c.Small α (z t))
    (he : ∀ t s, s < c.N → |c.energyAt (z t) s - E| ≤ ψ)
    (hx : ∀ t e (i : c.Time e), ‖(z t).1 e i - Y₀ e i‖ ≤ ψ) :
    ∃ Y : X → Run, c.Paired a R β C E ω (dragOf β ω γ) η U ε T τ u m z Y := by
  let P := fun t => c.Companion a R β C E ω (dragOf β ω γ) η U ε T τ u m (z t)
  suffices hl : ∀ t e (i j : c.Time e), j.val = i.val+1 → ∃ x v D,
      c.Segment a R β ω (dragOf β ω γ) ε T τ u m (z t) (c.stamp e i) x v D ∧
      P t e i j x v D by
    obtain ⟨Y,hY,hP⟩ := assemble P hl
    exact ⟨Y,hY,hP⟩
  intro t e i j hj
  have hlt := c.source_lt e hj
  obtain ⟨f,g,href⟩ := h e i j hj
  have hnear := near_input h₄ (hz t) (hs t) β ε e i (Y₀ e i)
    (((hf.boxes M e.val).schedule.err_le _).trans hψ) (he t _ hlt) (hx t e i)
  refine stop_near (a := a) (R := R) (ω := ω) (δ := dragOf β ω γ)
    (T := T) (τ := τ) (u := u) (m := m) (L := arcCost a R e.val)
    hj ?_ hnear (hε _ hlt) hE hb (hrad _ hlt) href
  unfold drag
  rw [c.unit_edge a R e hj]
  exact physical_band hf e.isLt href.ideal (ha _)

end Kirchhoff.Unified.Stage.Restore.Clock
