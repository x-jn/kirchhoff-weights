module

public import Kirchhoff.Certificate.Symbolic
public import Kirchhoff.Slow.Chain
public import Kirchhoff.Slow.Itinerary
public import Kirchhoff.Slow.ScheduleInverse
public import Kirchhoff.Slow.WordEstimate

@[expose] public section

/-!
# Physical words, limiting schedules and simultaneous inverses

Use the same periodic section points to compute the physical periods,
the two shear and action pairs, and the limiting sum of the elementary
increments. The signs select A for the first issuing word and B for the
second. The two finite schedules and all inverse bounds can be chosen
before introducing the detuning.
-/

noncomputable section

namespace Kirchhoff.Slow.WordSolvers

open Filter Set
open scoped Topology
open Kirchhoff.Itinerary Kirchhoff.Cascade Kirchhoff.Cascade.Letter
open Kirchhoff.Certificate Kirchhoff.Certificate.Symbolic
open Chain Matching

/-- The replaced oscillator inside an ordered two-mode pair. -/
def index : Letter → Fin 2
  | F => 0
  | G => 1

/-- A low or high word, chosen for the frequency currently being moved. -/
def select (j : Letter) (t : Bool) : Word := if t then high j else low j

variable (h : AllRows) (j : Letter) (P : Word)

/-- The integrals on one elementary return before the prescribed sign changes. -/
def arcC (i : Node) : ℝ :=
  Physical.phaseC (h.periodicPoint i) (Physical.time (h.periodicPoint i)) (index j)

def arcD (i : Node) : ℝ :=
  Physical.phaseD (h.periodicPoint i) (Physical.time (h.periodicPoint i)) (index j)

def rate : ℝ := -h.shear P (index j)

def amplitude : ℝ := h.ratio P (index j)

theorem arc_bounds (i : Node) :
    (Table.output i).Cf.Mem (arcC h F i) ∧ (Table.output i).Df.Mem (arcD h F i) ∧
    (Table.output i).Cg.Mem (arcC h G i) ∧ (Table.output i).Dg.Mem (arcD h G i) :=
  h.periodic_arcs i

theorem totals :
    totalArc (arcC h j) P = h.shear P (index j) ∧
    totalArc (arcD h j) P = h.action P (index j) :=
  Physical.word_integrals (h.boxed P) (h.closes P) (index j)

theorem ratio_eq : ratio (arcC h j) (arcD h j) P = amplitude h j P := by
  rw [ratio, (totals h j P).1, (totals h j P).2]
  rfl

/-- Strict orientation and signs for the physical integrals, obtained
from the arc enclosures of the same periodic solution. -/
theorem parameters :
    (0 < amplitude h j (low j) ∧ amplitude h j (low j) < amplitude h j (high j)) ∧
    ∀ Q : Word, 0 < rate h j Q ∧ 0 < h.action Q (index j) ∧
      h.action Q (index j) = rate h j Q * amplitude h j Q ^ 2 ∧
      0 < Chain.quarterTime (arcC h j) (arcD h j) Q := by
  obtain ⟨ho,ha⟩ := strict_orders (c := arcC h) (d := arcD h) (arc_bounds h) j
  constructor
  · rwa [ratio_eq, ratio_eq] at ho
  · intro Q
    specialize ha Q
    rw [(totals h j Q).1, (totals h j Q).2, ratio_eq] at ha
    exact ⟨neg_pos.mpr ha.1,ha.2⟩

theorem amplitude_pos : 0 < amplitude h j P := by
  have ha := (parameters h j).2 P
  exact Real.sqrt_pos.mpr (div_pos ha.2.1 ha.1)

theorem quarter_eq :
    Pendulum.quarterTime (rate h j P) (amplitude h j P) =
    Chain.quarterTime (arcC h j) (arcD h j) P := by
  have ha := (parameters h j).2 P
  rw [Pendulum.quarterTime_eq ha.1 (amplitude_pos h j P) ha.2.2.1,
    Chain.quarterTime, (totals h j P).1, (totals h j P).2]
  rfl

/-- The periodic input to the fast recurrence is in frame coordinates. -/
def frameOrbit (σ : ℤ → Word) (n : ℤ) : Plane :=
  coords (labels σ n) (h.orbit σ n)

theorem frameOrbit_spec (σ : ℤ → Word) :
    IsOrbit Section.radius (OnPath (edge Physical.returnMap) (labels σ)) (frameOrbit h σ) :=
  (h.orbit_spec σ).toFrame

theorem periodic_point {n : ℕ} (hn : n < P.hits) :
    h.periodicPoint (Physical.cycleNode P n) =
      chart (labels (fun _ ↦ P) n) (frameOrbit h (fun _ ↦ P) n) := by
  rw [h.periodicPoint_eq (Physical.cycleNode_mem P n), Physical.cycleNode_eq hn,
    indexed_at _ P hn, frameOrbit, chart_coords]

theorem word_sums :
    (∑ i ∈ Finset.range P.hits, arcC h j (Physical.cycleNode P i)) = -rate h j P ∧
    (∑ i ∈ Finset.range P.hits, arcD h j (Physical.cycleNode P i)) =
      rate h j P * amplitude h j P ^ 2 := by
  rw [← Physical.sum_cycleNode P (arcC h j), ← Physical.sum_cycleNode P (arcD h j)]
  have ha := (parameters h j).2 P
  exact ⟨(totals h j P).1.trans (neg_neg _).symm, (totals h j P).2.trans ha.2.2.1⟩

/-- In particular all ninety elementary hits of B contribute one Euler
increment of its own limiting field. -/
theorem word_field (x : Plane) :
    (∑ i ∈ Finset.range P.hits, Increments.translated
      (Increments.physical (arcC h j (Physical.cycleNode P i))
        (arcD h j (Physical.cycleNode P i))) x) =
      Pendulum.field (rate h j P) (amplitude h j P) x :=
  Increments.field_from_arcs (C := fun i ↦ arcC h j (Physical.cycleNode P i))
    (D := fun i ↦ arcD h j (Physical.cycleNode P i)) (word_sums h j P).1 (word_sums h j P).2 x

/-- The derivative of one certified fast step in the receiving chart. -/
def fast (σ : ℤ → Word) (n : ℤ) : Plane →L[ℝ] Plane :=
  fderiv ℝ (OnPath (edge Physical.returnMap) (labels σ) n) (frameOrbit h σ n)

set_option maxRecDepth 4096 in
theorem frame_inverse (σ : ℤ → Word) :
    Bilateral.HasInverse (fast h σ) (fun _ ↦ 1) (250 / 19) := by
  have hp := path_labels σ
  have he (n : ℤ) := Table.mixed_encloses (hp n) (h.raw_bounds (labels σ n))
  rw [show (250 / 19 : ℝ) = 1 / (1 - Table.rate) by norm_num [Table.rate]]
  exact Bilateral.inverse_of_enclosures_one
    (fun n ↦ Table.mixed_bounds (hp n)) he (frameOrbit_spec h σ).1

/-- No dependence on the detuning, the type of route, or the number
of copies appears in this estimate. -/
theorem fast_solver (σ : ℤ → Word) :
    ∃ U : SolutionOperator (fast h σ), ‖U.op‖ ≤ 250 / 19 :=
  SolutionOperator.of_unweighted (frame_inverse h σ)

abbrev α := rate h j (low j)
abbrev L := amplitude h j (low j)
abbrev β := rate h j (high j)
abbrev H := amplitude h j (high j)

theorem α_pos : 0 < α h j := ((parameters h j).2 _).1
theorem β_pos : 0 < β h j := ((parameters h j).2 _).1
theorem L_pos : 0 < L h j := (parameters h j).1.1
theorem H_pos : 0 < H h j := amplitude_pos h j _
theorem L_lt_H : L h j < H h j := (parameters h j).1.2

/-- One choice of the complete slow data, including the constant
inverses at the two ends. -/
structure ScheduleSolvers (a ℓ b u : ℝ) where
  p : List Plane
  connection : Pendulum.Connection a ℓ b u p
  K : ℝ
  one_le : 1 ≤ K
  solver : SolutionOperator (Pendulum.linear a ℓ b u p)
  pastSolver : SolutionOperator (fun _ ↦
    fderiv ℝ (Pendulum.flow a ℓ 1) Pendulum.left)
  futureSolver : SolutionOperator (fun _ ↦
    fderiv ℝ (Pendulum.cycle a ℓ b u) 0)
  norm_le : ‖solver.op‖ ≤ K
  past_le : ‖pastSolver.op‖ ≤ K
  future_le : ‖futureSolver.op‖ ≤ K

abbrev Plan := ScheduleSolvers (α h j) (L h j) (β h j) (H h j)

theorem exists_plan : Nonempty (Plan h j) := by
  obtain ⟨p,K,G,G₁,G₂,hc,hK,hG,hG₁,hG₂⟩ :=
    Pendulum.limiting_solvers (α_pos h j) (L_pos h j) (β_pos h j) (L_lt_H h j)
  exact ⟨⟨p,hc,K,hK,G,G₁,G₂,hG,hG₁,hG₂⟩⟩

def plan := Classical.choice (exists_plan h j)

/-- The six slow inverse bounds and the uniform fast inverse bound
are all fixed before choosing ε. -/
def bound : ℝ := max (250 / 19) (max (plan h F).K (plan h G).K)

theorem fast_le : 250 / 19 ≤ bound h := le_max_left _ _

theorem slow_le : (plan h j).K ≤ bound h := by
  apply le_trans _ (le_max_right _ _)
  cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem bound_pos : 0 < bound h := lt_of_lt_of_le (by norm_num) (fast_le h)

theorem solvers (σ : ℤ → Word) :
    (∃ U : SolutionOperator (fast h σ), ‖U.op‖ ≤ bound h) ∧
      ‖(plan h j).solver.op‖ ≤ bound h ∧
      ‖(plan h j).pastSolver.op‖ ≤ bound h ∧
      ‖(plan h j).futureSolver.op‖ ≤ bound h := by
  obtain ⟨U,hU⟩ := fast_solver h σ
  have hK := slow_le h j
  exact ⟨⟨U,hU.trans (fast_le h)⟩, (plan h j).norm_le.trans hK,
    (plan h j).past_le.trans hK, (plan h j).future_le.trans hK⟩


/-- Receiver word stream starts with the high-amplitude quarter.
The floor counts are in words. -/
theorem periodic_eq (a ℓ b u ε : ℝ) :
    Schedule.periodic (select j) a ℓ b u ε =
      alternating j (copies (Pendulum.quarterTime b u) ε)
        (copies (Pendulum.quarterTime a ℓ) ε) := by
  funext i
  simp [Schedule.periodic, Schedule.future, alternating, copies, select]
  rfl

/-- The transition joins the same half-codes used for planar links. -/
theorem labels_left (a ℓ b u : ℝ) (p : List Plane) (ε : ℝ)
    {i : ℤ} (hi : i < 0) :
    labels (Schedule.code (select j) a ℓ b u p ε) i = Chain.left j i :=
  Schedule.labels_left _ _ _ _ _ _ _ hi

theorem labels_right (a ℓ b u : ℝ) (p : List Plane) (ε : ℝ)
    {i : ℤ} (hi : 0 ≤ i) :
    labels (Schedule.code (select j) a ℓ b u p ε)
      (Schedule.hitStart (select j) a ℓ b u p ε 1 + i) =
      Chain.right j (copies (Pendulum.quarterTime b u) ε)
        (copies (Pendulum.quarterTime a ℓ) ε) i := by
  rw [Schedule.labels_right _ _ _ _ _ _ _ hi, periodic_eq]
  rfl

theorem future_hits (a ℓ b u ε : ℝ) :
    (Schedule.hits (select j) ε (Schedule.future a ℓ b u) : ℤ) =
      cycleHits j (copies (Pendulum.quarterTime b u) ε)
        (copies (Pendulum.quarterTime a ℓ) ε) := by
  simp [Schedule.future, cycleHits, copies, select]


/-- Number of complete copies of a given word in the periodic end. -/
def count (ε : ℝ) : ℕ :=
  copies (Pendulum.quarterTime (rate h j P) (amplitude h j P)) ε

theorem count_eq (ε : ℝ) :
    count h j P ε = copies (Chain.quarterTime (arcC h j) (arcD h j) P) ε := by
  rw [count, quarter_eq]

theorem count_bounds {ε : ℝ} (he : 0 < ε) :
    (count h j P ε : ℝ) * ε ≤ Chain.quarterTime (arcC h j) (arcD h j) P ∧
      Chain.quarterTime (arcC h j) (arcD h j) P < ((count h j P ε : ℝ) + 1) * ε := by
  rw [count_eq]
  exact copies_bounds ((parameters h j).2 P).2.2.2 he

def long (n : ℕ) (ε : ℝ) :=
  Schedule.Long (α h j) (L h j) (β h j) (H h j) (plan h j).p n ε

theorem eventually_long (n : ℕ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, long h j n ε :=
  Schedule.eventually_long (α_pos h j) (L_pos h j) (β_pos h j) (H_pos h j)
    (plan h j).connection.positive n

theorem counts {n : ℕ} {ε : ℝ} (he : long h j n ε) :
    n < count h j (high j) ε ∧ n < count h j (low j) ε := by
  have he' := he.2 1
  rw [Schedule.stays, ite_eq_right (by norm_num), ite_eq_right (by norm_num), Schedule.future] at he'
  exact ⟨he' _ (List.mem_cons_self ..),
    he' _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

/-- All stays in both schedules become long at the same detunings. -/
theorem both (n : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (0 < ε ∧ 1 < dilation ε ∧ dilation ε < 18 / 5) ∧
      ∀ i : Letter, long h i n ε ∧ n < count h i (high i) ε ∧ n < count h i (low i) ε := by
  filter_upwards [small_dilation, eventually_all.mpr (fun i ↦ eventually_long h i n)]
    with ε he hall
  exact ⟨he, fun i ↦ ⟨hall i, counts h i (hall i)⟩⟩

/-- Arbitrary additional eventual conditions may be enforced at the same
positive detuning for the two transfers. -/
theorem common {U : Set ℝ} (hU : U ∈ 𝓝[>] (0 : ℝ)) (n : ℕ) :
    ∃ ε ∈ U,
      (0 < ε ∧ 1 < dilation ε ∧ dilation ε < 18 / 5) ∧
      ∀ i : Letter, long h i n ε ∧ n < count h i (high i) ε ∧ n < count h i (low i) ε :=
  ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ U from hU).and (both h n)).exists

end Kirchhoff.Slow.WordSolvers
