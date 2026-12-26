module

public import Unified.RestoreClock
public import Unified.RestoreSection
public import Unified.StageDamping
public import Damping.ArcsEvent

@[expose] public section

/-!
# The physical inputs and outputs of an arc

A trial specifies one chronological energy and all pairs except the
marked low pair. Durations are measured in the unit of the source
edge. The three outputs use the very same solution on that edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes
open Cascade.Directions (Pair Op asPair ofPairOp)
open Damping.Arcs Set

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

def unit (a R : ℝ) (s : ℕ) : ℝ :=
  Damping.Waits.freq R a (Damping.Waits.nodeGen c.short c.long c.out s)

omit [NeZero p] in
theorem unit_pos {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (s : ℕ) :
    0 < c.unit a R s := Damping.Waits.freq_pos hR ha _

theorem unit_edge (a R : ℝ) (e : Fin M) {i j : c.Time e} (h : j.val = i.val+1) :
    c.unit a R (c.stamp e i) = R * a ^ (e.val/4) := by
  rw [unit, Damping.Waits.nodeGen_of_edge _ _ _ (c.stamp_mem e i).1 (c.stamp_lt h)]
  rfl

def omitted (s : ℕ) : Label := low (c.mark s)

def energyAt (x : c.Path) (s : ℕ) : ℝ := x.2.2 ⟨min s c.N, by omega⟩

def chart (x : c.Path) (s : ℕ) : Modal.Mark.Chart Label := fun l => c.read s l x

def margin (β : ℝ) (x : c.Path) (s : ℕ) : ℝ :=
  available (support M) (c.omitted s) β (c.energyAt x s) (c.chart x s)

def state (β : ℝ) (ε : ℕ → ℝ) (x : c.Path) (s : ℕ) : Modal.Mark.Chart Label :=
  sectionPair (support M) (c.omitted s) (ε s) β (c.energyAt x s) (c.chart x s)

theorem energyAt_eq (x : c.Path) {s : ℕ} (hs : s ≤ c.N) :
    c.energyAt x s = x.2.2 ⟨s,by omega⟩ :=
  congrArg x.2.2 (Fin.ext (min_eq_left hs))

theorem state_active (β : ℝ) (ε : ℕ → ℝ) {x : c.Path} (hx : c.Matches x)
    (e : Fin M) (i : c.Time e) (j : c.Axis e) :
    c.state β ε x (c.stamp e i) (c.label e i j) = x.1 e i j :=
  (sectionPair_other (c.label_ne_low e i j)).trans (c.read_active hx e i j)

theorem state_passive (β : ℝ) (ε : ℕ → ℝ) {x : c.Path} (hx : c.Matches x)
    (b : c.Slot) (u : b.Local c.N) :
    c.state β ε x (b.index u) (c.slotLabel b) = x.2.1 b u :=
  (sectionPair_other (c.slot_ne_low b u)).trans (c.read_passive hx b u)

theorem state_low (β : ℝ) (ε : ℕ → ℝ) (x : c.Path) (s : ℕ) :
    c.state β ε x s (c.omitted s) = (0, ε s * Real.sqrt (c.margin β x s)) := by
  rw [state,sectionPair,ite_eq_left rfl]
  rfl

theorem continuous_energyAt (s : ℕ) : Continuous (fun x : c.Path => c.energyAt x s) :=
  (continuous_apply _).comp continuous_snd.snd

theorem continuous_margin (β : ℝ) (s : ℕ) :
    Continuous (fun x : c.Path => c.margin β x s) := by
  have hc (l : Label) : Continuous (fun x : c.Path => c.chart x s l) := (c.read s l).continuous
  unfold margin available potential
  have he := c.continuous_energyAt s
  fun_prop

theorem continuous_state (β : ℝ) (ε : ℕ → ℝ) (s : ℕ) :
    Continuous (fun x : c.Path => c.state β ε x s) := by
  apply continuous_pi
  intro l
  by_cases hl : l = c.omitted s
  · subst l
    simp_rw [state_low]
    exact continuous_const.prodMk (continuous_const.mul (c.continuous_margin β s).sqrt)
  · simp only [state,sectionPair_other hl]
    exact (c.read s l).continuous

end Kirchhoff.Unified.Stage.Restore.Clock

namespace Kirchhoff.Unified.Stage.Restore

open Cascade Cascade.EdgeTypes
open Cascade.Directions (Pair)
open Damping.Arcs Set

/-- Each initial value problem runs to a common comparison time T s.
The actual map reads it at the shorter stopping time D s. -/
structure Run where
  T : ℕ → ℝ
  x : ℕ → Label → ℝ → ℝ
  v : ℕ → Label → ℝ → ℝ
  D : ℕ → ℝ

def Run.endPair (r : Run) (s : ℕ) (l : Label) : Pair := (r.x s l (r.D s), r.v s l (r.D s))

namespace Clock

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

def activeOut (r : Run) : c.State := fun e i j =>
  r.endPair (c.stamp e i) (kept p c.tag e.val (side (i.val+1)) j)

def drag (a R : ℝ) (δ : Label → ℝ) (s : ℕ) (l : Label) := δ l / c.unit a R s

def exponentAt (a R : ℝ) (δ : Label → ℝ) (r : Run) (b : c.Slot) (s : ℕ) :=
  c.drag a R δ s (c.slotLabel b) * r.D s

def cost (a R : ℝ) (δ : Label → ℝ) (r : Run) (s : ℕ) :=
  Damping.Arcs.loss (support M) (c.drag a R δ s) (r.v s) 0 (r.D s)

theorem exponent_eq (a R β : ℝ) (g : Label → ℝ) (r : Run) (b : c.Slot) :
    c.exponentAt a R (fun l => Real.sqrt β * g l) r b =
      Stage.exponent a R β (g (c.slotLabel b)) c.short c.long c.out r.D := rfl

/-- These are conditions on each separate initial value problem. In
particular no agreement between different arcs is required here. -/
def Launched (a R β : ℝ) (ω δ : Label → ℝ) (ε : ℕ → ℝ) (z : c.Path) (r : Run) : Prop :=
  ∀ s < c.N, IsArc (support M) β (fun l => ω l / c.unit a R s)
    (c.drag a R δ s) (r.x s) (r.v s) (Icc 0 (r.T s)) ∧
    ∀ l ∈ support M, (r.x s l 0,r.v s l 0) = c.state β ε z s l

/-- A designated crossing, before any matching equations are imposed. -/
def Stopped (a R : ℝ) (ω : Label → ℝ) (ε : ℕ → ℝ) (r : Run) : Prop :=
  ∀ s < c.N, ∃ τ w m, Hit (r.T s) τ w (ε (s+1)) m
    (ω (c.omitted (s+1)) / c.unit a R s)
    (r.x s (c.omitted (s+1))) (r.v s (c.omitted (s+1))) (r.D s)

variable {c} {a R β : ℝ} {ω δ : Label → ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Run}

omit [NeZero p] in
theorem Stopped.duration (h : c.Stopped a R ω ε r) {s : ℕ} (hs : s < c.N) :
    0 < r.D s ∧ r.D s < r.T s := by
  obtain ⟨_,_,_,hh⟩ := h s hs
  exact hh.duration

theorem Stopped.arrival (h : c.Stopped a R ω ε r)
    (ha : 0 < a) (hR : 0 < R) (hω : ∀ l ∈ support M, 0 < ω l)
    {s : ℕ} (hs : s < c.N) :
    |ε (s+1)| = 1 ∧ r.x s (c.omitted (s+1)) (r.D s) = 0 ∧
      0 < ε (s+1) * r.v s (c.omitted (s+1)) (r.D s) := by
  obtain ⟨_,_,_,hh⟩ := h s hs
  have hv := hh.margin.trans_le (hh.sign_speed _ (Ioo_subset_Icc_self hh.arrival))
  rw [mul_left_comm] at hv
  exact ⟨hh.sign,hh.zero,pos_of_mul_pos_right hv
    (div_pos (hω _ (c.low_mem_of_step hs).2) (c.unit_pos ha hR _)).le⟩

theorem Launched.restrict (h : c.Launched a R β ω δ ε z r)
    (ht : c.Stopped a R ω ε r) {s : ℕ} (hs : s < c.N) :
    IsArc (support M) β (fun l => ω l / c.unit a R s)
      (c.drag a R δ s) (r.x s) (r.v s) (Icc 0 (r.D s)) :=
  (h s hs).1.mono (Icc_subset_Icc_right (ht.duration hs).2.le)

theorem Launched.initial_energy (h : c.Launched a R β ω δ ε z r)
    {s : ℕ} (hs : s < c.N) (hε : |ε s| = 1) (hm : 0 ≤ c.margin β z s) :
    energy (support M) β (r.x s) (r.v s) 0 = c.energyAt z s :=
  sectionPair_energy (c.low_mem_of_step hs).1 hε hm (h s hs).2

theorem active_out_eq (c : Clock σ p M) (r : Run)
    (e : Fin M) {i j : c.Time e} (h : j.val = i.val + 1) (k : c.Axis e) :
    c.activeOut r e i k = r.endPair (c.stamp e i) (c.label e j k) := by
  simp only [activeOut,label,h]

/-- Existence up to an arbitrary finite comparison time on every
trial with a real signed energy root. -/
theorem launch (ha : 0 < a) (hR : 0 < R) (hβ : 0 < β) (ω : Label → ℝ)
    (hδ : ∀ l ∈ support M, 0 ≤ δ l) (hε : ∀ s < c.N, |ε s| = 1)
    (hm : ∀ s < c.N, 0 ≤ c.margin β z s) (T : ℕ → ℝ) :
    ∃ r : Run, r.T = T ∧ c.Launched a R β ω δ ε z r := by
  have h (s : ℕ) : ∃ x v : Label → ℝ → ℝ, s < c.N →
      IsArc (support M) β (fun l => ω l / c.unit a R s) (c.drag a R δ s) x v (Icc 0 (T s)) ∧
      ∀ l ∈ support M, (x l 0,v l 0) = c.state β ε z s l := by
    by_cases hs : s < c.N
    · obtain ⟨x,v,hx,hv,_⟩ := sectionPair_arc
        (ρ := fun l => ω l / c.unit a R s) (d := c.drag a R δ s)
        (c.low_mem_of_step hs).1 hβ (fun l hl => div_nonneg (hδ l hl)
          (c.unit_pos ha hR s).le) (hε s hs) (hm s hs) (T s)
      exact ⟨x,v,fun _ => ⟨hx,hv⟩⟩
    · exact ⟨0,0,fun h => (hs h).elim⟩
  choose x v hx using h
  exact ⟨⟨T,x,v,0⟩,rfl,hx⟩

/-- The sign and size estimates on the designated window suffice
to stop all the separate arcs. -/
theorem Launched.stop (h : c.Launched a R β ω δ ε z r)
    (hg : ∀ s < c.N, ∃ τ w m e, Gate (r.T s) τ w (ε (s+1)) m ∧
      |r.x s (c.omitted (s+1)) τ| ≤ e ∧ e < m * w ∧
      ∀ u ∈ Icc (τ-w) (τ+w), m ≤ ε (s+1) *
        (ω (c.omitted (s+1)) / c.unit a R s * r.v s (c.omitted (s+1)) u)) :
    ∃ D, c.Stopped a R ω ε { r with D := D } ∧ c.Launched a R β ω δ ε z { r with D := D } := by
  have hstop (s : ℕ) : ∃ D, s < c.N → ∃ τ w m,
      Hit (r.T s) τ w (ε (s+1)) m (ω (c.omitted (s+1)) / c.unit a R s)
        (r.x s (c.omitted (s+1))) (r.v s (c.omitted (s+1))) D := by
    by_cases hs : s < c.N
    · obtain ⟨τ,w,m,e,g,hx,he,hv⟩ := hg s hs
      let l := c.omitted (s+1)
      have hs' : Damped (r.T s) (ω l / c.unit a R s) (c.drag a R δ s l)
          (stiffness (support M) β (r.x s)) (r.x s l) (r.v s l) :=
        fun t ht => (h s hs).1 t ht _ (c.low_mem_of_step hs).2
      obtain ⟨D,hD,_⟩ := g.cross hs' hx he hv
      exact ⟨D,fun _ => ⟨τ,w,m,hD⟩⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose D hD using hstop
  exact ⟨D,hD,h⟩

end Clock
end Kirchhoff.Unified.Stage.Restore
