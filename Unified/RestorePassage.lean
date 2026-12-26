module

public import Unified.RestoreChain
public import Unified.RestoreMotion

@[expose] public section

/-!
# A family of arcs using common local gates

Each step may have a different comparison window. Only the trial
point varies inside a fixed step. Values beyond the terminal node
are chosen to be zero, including the otherwise unused final output.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Arcs Set

variable {σ : Type} {p M : ℕ} [NeZero p] {X : Type*} (c : Clock σ p M)

/-- Sufficient crossing conditions for a single state of a trial. -/
def Crosses (a R : ℝ) (ω : Label → ℝ) (ε τ w m : ℕ → ℝ) (r : Run) : Prop :=
  ∀ s < c.N, Gate (r.T s) (τ s) (w s) (ε (s+1)) (m s) ∧
    ∃ e, |r.x s (c.omitted (s+1)) (τ s)| ≤ e ∧ e < m s * w s ∧
      ∀ u ∈ Icc (τ s-w s) (τ s+w s), m s ≤ ε (s+1) *
        (ω (c.omitted (s+1)) / c.unit a R s * r.v s (c.omitted (s+1)) u)

/-- The stopping data. No bounds on variation in the trial variable
are part of the conditions. -/
structure Passage (a R β : ℝ) (ω δ : Label → ℝ) (ε T τ w m : ℕ → ℝ)
    (z : X → c.Path) (Y : X → Run) : Prop where
  launch : ∀ t, c.Launched a R β ω δ ε (z t) (Y t)
  time : ∀ t, (Y t).T = T
  hit : ∀ t s, s < c.N →
    Hit (T s) (τ s) (w s) (ε (s+1)) (m s)
      (ω (c.omitted (s+1)) / c.unit a R s)
      ((Y t).x s (c.omitted (s+1))) ((Y t).v s (c.omitted (s+1))) ((Y t).D s)
  pad : ∀ t s, c.N ≤ s → (Y t).D s = 0 ∧ (Y t).x s = 0 ∧ (Y t).v s = 0

/-- The conditions on the individual, unstopped comparison intervals. -/
def Windows (a R β : ℝ) (ω δ : Label → ℝ) (T : ℕ → ℝ) (Y : X → Run) : Prop :=
  ∀ s < c.N, ∃ K r W L,
    Scale (support M) K r W (fun l => ω l / c.unit a R s) (c.drag a R δ s) L ∧
    ∀ t, Bounded (support M) β K (T s) r W (fun l => ω l / c.unit a R s)
      (c.drag a R δ s) ((Y t).x s) ((Y t).v s)

variable {c} {a R β d b : ℝ} {ω δ : Label → ℝ} {ε T τ w m : ℕ → ℝ}
    {z : X → c.Path} {Y : X → Run}

theorem Passage.stop (h : c.Passage a R β ω δ ε T τ w m z Y) (t : X) :
    c.Stopped a R ω ε (Y t) := by
  intro s hs
  rw [h.time t]
  exact ⟨_,_,_,h.hit t s hs⟩

theorem Passage.duration (h : c.Passage a R β ω δ ε T τ w m z Y)
    (hl : ∀ s < c.N, d ≤ τ s-w s) (hu : ∀ s < c.N, τ s+w s ≤ b)
    (t : X) (s : ℕ) (hs : s < c.N) : (Y t).D s ∈ Icc d b :=
  Icc_subset_Icc (hl s hs) (hu s hs) (Ioo_subset_Icc_self (h.hit t s hs).arrival)

theorem Passage.unique (h : c.Passage a R β ω δ ε T τ w m z Y)
    (t : X) {s : ℕ} (hs : s < c.N) {u : ℝ} (hu : u ∈ Icc (τ s-w s) (τ s+w s))
    (hz : (Y t).x s (c.omitted (s+1)) u = 0) : u = (Y t).D s :=
  (h.hit t s hs).unique u hu hz

/-- Stop every launched orbit on its designated gate. The trial set can be arbitrary. -/
theorem passage_of_crossings
    (h : ∀ t, ∃ r : Run, r.T = T ∧ c.Launched a R β ω δ ε (z t) r ∧
      c.Crosses a R ω ε τ w m r) :
    ∃ Y : X → Run, c.Passage a R β ω δ ε T τ w m z Y := by
  choose r ht hl hg using h
  have hstop (t : X) (s : ℕ) : ∃ D, s < c.N →
      Hit (T s) (τ s) (w s) (ε (s+1)) (m s)
        (ω (c.omitted (s+1)) / c.unit a R s)
        ((r t).x s (c.omitted (s+1))) ((r t).v s (c.omitted (s+1))) D := by
    by_cases hs : s < c.N
    · obtain ⟨g,e,hx,he,hv⟩ := hg t s hs
      let l := c.omitted (s+1)
      have hs' : Damped ((r t).T s) (ω l / c.unit a R s) (c.drag a R δ s l)
          (stiffness (support M) β ((r t).x s)) ((r t).x s l) ((r t).v s l) :=
        fun u hu => (hl t s hs).1 u hu _ (c.low_mem_of_step hs).2
      obtain ⟨D,hD,_⟩ := g.cross hs' hx he hv
      rw [ht t] at hD
      exact ⟨D,fun _ => hD⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose D hD using hstop
  let Y : X → Run := fun t => ⟨T,fun s => if s < c.N then (r t).x s else 0,
    fun s => if s < c.N then (r t).v s else 0,fun s => if s < c.N then D t s else 0⟩
  refine ⟨Y,?_,fun _ => rfl,?_,?_⟩
  · intro t s hs
    simpa only [Y,ite_eq_left hs,ht t] using hl t s hs
  · intro t s hs
    simpa only [Y,ite_eq_left hs] using hD t s hs
  · intro t s hs
    simp only [Y,ite_eq_right (not_lt_of_ge hs),and_self]

theorem launch_passage (ha : 0 < a) (hR : 0 < R) (hβ : 0 < β)
    (hδ : ∀ l ∈ support M, 0 ≤ δ l) (hε : ∀ s < c.N, |ε s| = 1)
    (hm : ∀ t s, s < c.N → 0 ≤ c.margin β (z t) s)
    (hg : ∀ t (r : Run), r.T = T → c.Launched a R β ω δ ε (z t) r →
      c.Crosses a R ω ε τ w m r) :
    ∃ Y : X → Run, c.Passage a R β ω δ ε T τ w m z Y := by
  apply passage_of_crossings
  intro t
  obtain ⟨r,ht,hl⟩ := launch ha hR hβ ω hδ hε (hm t) T
  exact ⟨r,ht,hl,hg t r ht hl⟩

end Kirchhoff.Unified.Stage.Restore.Clock

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Arcs Set

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {X ι : Type*} {a R β : ℝ} {ω δ : Label → ℝ} {ε T τ w m : ℕ → ℝ}
    {z : X → c.Path} {Y : X → Run}

/-- For continuity at a fixed finite stage there is no need for
a uniform bound in the number or size of frequencies. -/
private theorem finite_control {I : Finset ι} {ρ d : ι → ℝ} {b E : ℝ}
    {x v : X → ι → ℝ → ℝ} (hβ : 0 < β) (hd : ∀ i ∈ I, 0 ≤ d i ∧ d i ≤ |ρ i|)
    (ht : X → 0 ≤ b)
    (hs : ∀ t, IsArc I β ρ d (x t) (v t) (Icc 0 b))
    (he : ∀ t, energy I β (x t) (v t) 0 ≤ E) :
    ∃ K r W L, Scale I K r W ρ d L ∧
      ∀ t, Bounded I β K b r W ρ d (x t) (v t) := by
  let A := ∑ i ∈ I, (|ρ i| + ρ i ^ 2)
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (sq_nonneg _)
  let K := 1 + β + β⁻¹ + |E| + A
  have hi := inv_pos.mpr hβ
  have hK : 1 ≤ K := by unfold K; linarith [abs_nonneg E]
  have h₀ := zero_le_one.trans hK
  have hb : β ≤ K := by unfold K; linarith [abs_nonneg E]
  have hinv : β⁻¹ ≤ K := by unfold K; linarith [abs_nonneg E]
  have hE : E ≤ K := by unfold K; linarith [le_abs_self E]
  have hu : A ≤ K := by unfold K; linarith [abs_nonneg E]
  have hf (i : ι) (hm : i ∈ I) : |ρ i| ≤ K ∧ ρ i ^ 2 ≤ K := by
    have hx : |ρ i| + ρ i ^ 2 ≤ A :=
      Finset.single_le_sum (f := fun j => |ρ j| + ρ j ^ 2)
        (fun _ _ => add_nonneg (abs_nonneg _) (sq_nonneg _)) hm
    exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans (hx.trans hu),
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hx.trans hu)⟩
  refine ⟨K,K,0,1,?_,?_⟩
  · refine ⟨fun _ _ => le_rfl,?_,?_,?_⟩
    · intro i _
      simpa using hK
    · intro i hm
      simpa using (hf i hm).1
    · intro i hm
      simpa using (hd i hm).2.trans (hf i hm).1
  · intro t
    refine ⟨⟨hK,ht t,h₀,hβ,hb,?_,fun _ _ => le_rfl,?_,?_,fun i h => (hd i h).1,
      fun i h => (hd i h).2,?_⟩,hs t,(he t).trans hE,by simp [weighted]⟩
    · exact (inv_mul_cancel₀ hβ.ne').symm.trans_le (mul_le_mul_of_nonneg_right hinv hβ.le)
    · intro i hm
      simpa using (hf i hm).1
    · intro i hm
      simpa using (hf i hm).2
    · intro i hm
      simpa using ((hd i hm).2.trans (hf i hm).1).trans (le_mul_of_one_le_right h₀ hK)

theorem Passage.windows (h : c.Passage a R β ω δ ε T τ w m z Y)
    (ha : 0 < a) (hR : 0 < R) (hβ : 0 < β)
    (hδ : ∀ i ∈ support M, 0 ≤ δ i ∧ δ i ≤ |ω i|)
    (hε : ∀ s < c.N, |ε s| = 1) (hm : ∀ t s, s < c.N → 0 ≤ c.margin β (z t) s)
    {E : ℕ → ℝ} (he : ∀ t s, s < c.N → c.energyAt (z t) s ≤ E s) :
    c.Windows a R β ω δ T Y := by
  intro s hs
  have hu := c.unit_pos ha hR s
  refine finite_control (E := E s) hβ ?_ (fun t => (h.hit t s hs).mem.1.trans
    (h.hit t s hs).mem.2) ?_ ?_
  · intro i hi
    rw [abs_div,abs_of_pos hu]
    exact ⟨div_nonneg (hδ _ hi).1 hu.le,div_le_div_of_nonneg_right (hδ _ hi).2 hu.le⟩
  · intro t
    rw [← h.time t]
    exact (h.launch t _ hs).1
  · intro t
    exact ((h.launch t).initial_energy hs (hε s hs) (hm t s hs)).trans_le (he t s hs)

theorem Passage.windows_box {B : c.Box} {Y : B.box → Run}
    (h : c.Passage a R β ω δ ε T τ w m (fun t : B.box => t.val) Y)
    (ha : 0 < a) (hR : 0 < R) (hβ : 0 < β)
    (hδ : ∀ i ∈ support M, 0 ≤ δ i ∧ δ i ≤ |ω i|)
    (hε : ∀ s < c.N, |ε s| = 1)
    (hm : ∀ t : B.box, ∀ s < c.N, 0 ≤ c.margin β t.val s) :
    c.Windows a R β ω δ T Y := by
  let n (s : ℕ) : Fin (c.N+1) := ⟨min s c.N, by omega⟩
  apply h.windows ha hR hβ hδ hε hm (E := fun s => B.E₀ (n s) + B.energyRad (n s))
  intro t s _
  have hb := t.property.2.2.2.1 (n s)
  rw [Real.norm_eq_abs] at hb
  change t.val.2.2 (n s) ≤ _
  linarith only [(abs_le.mp hb).2]

end Kirchhoff.Unified.Stage.Restore.Clock

/-!
# Continuous trial maps on the signed chronological clock

The active pairs, the reduced transfers, the scalar damping
exponents and the common energy account use the same designated stops.
-/

namespace Kirchhoff.Unified.Stage.Restore.Clock.Passage

open Cascade Damping.Arcs
open Cascade.Directions (ofPairOp)
open Set

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {X : Type*} [TopologicalSpace X] {a R β : ℝ}
    {ω δ : Label → ℝ} {ε T τ w m : ℕ → ℝ} {z : X → c.Path} {Y : X → Run}
    (h : c.Passage a R β ω δ ε T τ w m z Y)
    (hz : Continuous z) (hw : c.Windows a R β ω δ T Y)

include h hz hw

theorem motion {s : ℕ} (hs : s < c.N) :
    ∃ K r W L, Motion (support M) (c.omitted (s+1)) β K (T s) r (τ s) (w s)
      (ε (s+1)) (m s) W L (fun l => ω l / c.unit a R s) (c.drag a R δ s)
      (fun t => (Y t).x s) (fun t => (Y t).v s) (fun t => (Y t).D s) := by
  obtain ⟨K,r,W,L,hscale,hb⟩ := hw s hs
  refine ⟨K,r,W,L,(c.low_mem_of_step hs).2,hscale,?_,hb,fun t => h.hit t s hs⟩
  intro l hl
  exact ((continuous_apply l).comp ((c.continuous_state β ε s).comp hz)).congr
    (fun t => ((h.launch t s hs).2 l hl).symm)

theorem duration_continuous (s : ℕ) :
    Continuous (fun t => (Y t).D s) := by
  by_cases hs : s < c.N
  · obtain ⟨_,_,_,_,hh⟩ := h.motion hz hw hs
    exact hh.duration
  · exact (continuous_const (y := (0:ℝ))).congr fun t => (h.pad t s (not_lt.mp hs)).1.symm

theorem end_continuous (s : ℕ) {l : Label} (hl : l ∈ support M) :
    Continuous (fun t => (Y t).endPair s l) := by
  by_cases hs : s < c.N
  · obtain ⟨_,_,_,_,hh⟩ := h.motion hz hw hs
    exact hh.output hl
  · exact (continuous_const (y := ((0:ℝ),(0:ℝ)))).congr (fun t => by
      rw [Run.endPair,(h.pad t s (not_lt.mp hs)).2.1,(h.pad t s (not_lt.mp hs)).2.2]
      rfl)

theorem active_continuous :
    Continuous (fun t => c.activeOut (Y t)) := by
  refine continuous_pi fun e => continuous_pi fun i => continuous_pi fun j => ?_
  exact h.end_continuous hz hw (c.stamp e i)
    (active_subset e.isLt (kept_active p c.tag e.val (side (i.val+1)) j))

theorem exponent_continuous (b : c.Slot) (s : ℕ) :
    Continuous (fun t => c.exponentAt a R δ (Y t) b s) :=
  continuous_const.mul (h.duration_continuous hz hw s)

theorem cost_continuous (s : ℕ) (hs : s < c.N) :
    Continuous (fun t => c.cost a R δ (Y t) s) := by
  obtain ⟨_,_,_,_,hh⟩ := h.motion hz hw hs
  exact hh.cost

theorem account_continuous (E : ℝ) :
    Continuous (fun t => energyUpdate E (c.cost a R δ (Y t)) c.N) :=
  continuous_energyUpdate (h.cost_continuous hz hw) E

theorem reduced_continuous {l : Label} (hl : l ∈ support M) (s : ℕ) :
    Continuous (fun t => c.reduced a R β ω δ (Y t) l s) := by
  by_cases hs : s < c.N
  · obtain ⟨_,_,_,_,hh⟩ := h.motion hz hw hs
    simp only [Clock.reduced,ite_eq_left hs,coefficient,h.time]
    rw [continuous_iff_continuousAt]
    intro t
    have hd : 0 ≤ ω l / c.unit a R s * (δ l / ω l) := by
      by_cases ho : ω l = 0
      · simp [ho]
      · rw [div_mul_div_comm, mul_comm (ω l) (δ l),mul_div_mul_right _ _ ho]
        exact (hh.control t).damp l hl
    exact (ofPairOp.continuous.comp (hh.reduced _ _ hd)).continuousAt
  · simp only [Clock.reduced,ite_eq_right hs]
    exact continuous_const

theorem transfer_continuous (b : c.Slot) (s : ℕ) :
    Continuous (fun t => c.transfer a R β ω δ (Y t) b s) :=
  h.reduced_continuous hz hw (c.slotLabel_mem b) s

end Kirchhoff.Unified.Stage.Restore.Clock.Passage
