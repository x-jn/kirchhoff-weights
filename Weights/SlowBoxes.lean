module

public import Weights.SlowArc

@[expose] public section

/-!
# Uniform signs on every complete word

We allow independent choices of hit points in all 91 boxes. Matching across a
hit is needed later, only to identify the product with the physical transfer.
-/

noncomputable section

namespace Kirchhoff.Weights.WordTransfer

open Modal Hyperbolic Set Filter Slow
open Itinerary hiding Point
open scoped Topology
open Slow.Section (Side)
open Slow.PhysicalLift (Order)
open Slow.Coordinates (Point)
open Slow.TripleFlight (initial freq)
open Certificate.Physical (phaseC phaseD time cycleNode sum_cycleNode inputBox compact_inputBox)
open Certificate.Symbolic (AllRows)
open Slow.Chain (totalArc)

abbrev Samples := Node → Point

def samples (B : ℝ) : Set Samples :=
  pi univ fun i => inputBox i ×ˢ Metric.closedBall (0 : Plane) B

theorem compact_samples (B : ℝ) : IsCompact (samples B) :=
  isCompact_univ_pi fun i => (compact_inputBox i).prod (isCompact_closedBall _ _)

theorem inBox {B : ℝ} {z : Samples} (hz : z ∈ samples B) (i : Node) :
    Certificate.Section.InBox i true (z i).1.1 (z i).1.2 :=
  (hz i (mem_univ _)).1

def wordEntries (σ : Order) (s : Side) (r ε : ℝ) (z : Samples) (P : Word) :=
  product (detune s ε) (fun n => entries σ s r ε (z (cycleNode P n))) P.hits

def shear (z : Samples) (k : Fin 2) (i : Node) :=
  phaseC (z i).1 (time (z i).1) k

def action (z : Samples) (k : Fin 2) (i : Node) :=
  phaseD (z i).1 (time (z i).1) k

variable (w : AllRows) (σ : Order) (s : Side) (r : ℝ) {B : ℝ} {z : Samples}

include w in
theorem signs (hz : z ∈ samples B) (k : Fin 2) (P : Word) :
    totalArc (shear z k) P < 0 ∧ 0 < totalArc (action z k) P := by
  let ι : Cascade.Letter → Fin 2
    | .F => 0
    | .G => 1
  have h := Chain.strict_orders (c := shear z ∘ ι) (d := action z ∘ ι)
    (fun i => w.arc_bounds (inBox hz i))
  fin_cases k
  · exact ⟨((h .F).2 P).1, ((h .F).2 P).2.1⟩
  · exact ⟨((h .G).2 P).1, ((h .G).2 P).2.1⟩

theorem word_base (hz : z ∈ samples B) (P : Word) :
    BaseEntries (wordEntries σ s r 0 z P)
      (totalArc (shear z (original s)) P) (totalArc (action z (original s)) P) := by
  rw [wordEntries, detune_zero, totalArc, totalArc, sum_cycleNode, sum_cycleNode]
  exact product_base (C := fun n => shear z (original s) (cycleNode P n))
    (D := fun n => action z (original s) (cycleNode P n))
    fun n _ => entries_base σ s r _ (inBox hz (cycleNode P n))

theorem sample_continuous (hz : z ∈ samples B) (i : Node) :
    ContinuousAt (fun y : ℝ × Samples => entries σ s r y.1 (y.2 i)) (0,z) := by
  have hp : ContinuousAt (fun y : ℝ × Samples => (y.1,y.2 i)) (0,z) :=
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).continuousAt
  exact ContinuousAt.comp' (x := ((0:ℝ),z))
    (f := fun y : ℝ × Samples => (y.1,y.2 i))
    (g := fun y : ℝ × Point => entries σ s r y.1 y.2)
    (entries_continuous σ s r (z i).2 (inBox hz i)) hp

theorem word_continuous (hz : z ∈ samples B) (P : Word) :
    ContinuousAt (fun y : ℝ × Samples => wordEntries σ s r y.1 y.2 P) (0,z) := by
  exact continuousAt_product (x := ((0:ℝ),z)) (n := P.hits)
    (δ := fun y : ℝ × Samples => detune s y.1)
    (f := fun y n => entries σ s r y.1 (y.2 (cycleNode P n)))
    ((detune_continuous s).continuousAt.comp' continuousAt_fst)
    (fun n _ => sample_continuous σ s r hz (cycleNode P n))


include w in
theorem eventually_word (B : ℝ) (P : Word) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ samples B,
      GoodEntries (detune s ε) (wordEntries σ s r ε z P) := by
  apply (compact_samples B).eventually_forall_of_forall_eventually
  intro z hz
  have hg : GoodEntries (detune s 0) (wordEntries σ s r 0 z P) := by
    rw [detune_zero]
    have hs := signs w hz (original s) P
    exact (word_base σ s r hz P).good hs.1 hs.2
  exact GoodEntries.eventually (δ := fun y : ℝ × Samples => detune s y.1)
    (p := fun y => wordEntries σ s r y.1 y.2 P) hg
    ((detune_continuous s).continuousAt.comp' continuousAt_fst) (word_continuous σ s r hz P)

def Uniform (σ : Order) (s : Side) (r B ε : ℝ) : Prop :=
  ∀ P : Word, ∀ z ∈ samples B, GoodEntries (detune s ε) (wordEntries σ s r ε z P)

include w in
theorem eventually_uniform (B : ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Uniform σ s r B ε := by
  filter_upwards [eventually_word w σ s r B .a, eventually_word w σ s r B .b] with ε ha hb P
  cases P
  · exact ha
  · exact hb

end Kirchhoff.Weights.WordTransfer
