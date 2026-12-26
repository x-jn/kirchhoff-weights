module

public import Weights.ClusterContinuity

@[expose] public section

/-!
# Causal reconstruction in the box of central paths

The input at step `n` is a parameter (a candidate path of central
coordinates) and the current deviations. The output of that step is a
continuous kernel on a unit interval. The recursion below determines
the latter and all spectral deviations with no extra fixed-point
variables. Continuity of the local rule is needed only in the regions
on which the arcs are used.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set
open scoped Classical

abbrev UnitArc (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  C(↥(Set.Icc (0:ℝ) 1), Family E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- Values off the unit intervals play no role. -/
def unpack (A : ℕ → UnitArc E) : Kernel E :=
  fun i t => if ht : t ∈ Icc (0:ℝ) 1 then A i ⟨t,ht⟩ else 0

theorem unpack_regular (A : ℕ → UnitArc E) : Regular (unpack A) := by
  intro i
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (Icc (0:ℝ) 1).domRestrict (unpack A i) = (A i : ↥(Icc (0:ℝ) 1) → _) := by
    funext t
    exact dite_eq_left t.property
  rw [h]
  exact (A i).continuous

@[simp] theorem slice_unpack (A : ℕ → UnitArc E) (i : ℕ) :
    slice (unpack_regular A) i = A i := by
  apply ContinuousMap.ext
  intro t
  exact dite_eq_left t.property

/-- The functions on the closed bands, with the topology of uniform
convergence on each band. -/
abbrev Responses (σ : ι → Param) (r : ι → ℝ) (E : Type*) [TopologicalSpace E] :=
  ∀ j, C(Band (σ j) (r j), E)

variable [CompleteSpace E] {σ : ι → Param} {r : ι → ℝ}

def responses (σ : ι → Param) (r : ι → ℝ) (z : ι → E) (A : ℕ → UnitArc E) (n : ℕ) :
    Responses σ r E :=
  fun j => deviations (unpack_regular A) (σ j) (r j) (z j) n

theorem responses_congr {A A' : ℕ → UnitArc E} {n : ℕ}
    (heq : ∀ i < n, A i = A' i) (σ : ι → Param) (r : ι → ℝ) (z : ι → E) :
    responses σ r z A n = responses σ r z A' n := by
  funext j
  apply deviations_congr
  intro i hi t _
  simp only [unpack, heq i hi]

/-- The arcs constructed strictly before node n. The zero values at
future indices are not read in forming the new deviations. -/
def prefixArcs (z : ι → E) (U : ℕ → Responses σ r E → UnitArc E) :
    ℕ → ℕ → UnitArc E
  | 0 => fun _ => 0
  | n+1 =>
    let A := prefixArcs z U n
    Function.update A n (U n (responses σ r z A n))

/-- Arc sequence associated to a candidate central path. -/
def reconstruct (z : ι → E) (U : ℕ → Responses σ r E → UnitArc E) :
    ℕ → UnitArc E :=
  fun i => prefixArcs z U (i+1) i

theorem prefixArcs_stable (z : ι → E) (U : ℕ → Responses σ r E → UnitArc E)
    (n : ℕ) : ∀ i < n, prefixArcs z U n i = reconstruct z U i := by
  induction n with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    intro i hi
    obtain hi'|rfl := lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)
    · rw [prefixArcs]
      exact (Function.update_of_ne hi'.ne _ _).trans (ih i hi')
    exact rfl

/-- The arcs and deviations actually obey the feedback rule. -/
theorem reconstruct_eq (z : ι → E) (U : ℕ → Responses σ r E → UnitArc E) (n : ℕ) :
    reconstruct z U n = U n (responses σ r z (reconstruct z U) n) := by
  change prefixArcs z U (n+1) n = _
  rw [prefixArcs]
  dsimp only
  rw [Function.update_self, responses_congr (prefixArcs_stable z U n)]

theorem reconstruct_unique (z : ι → E) (U : ℕ → Responses σ r E → UnitArc E)
    (A : ℕ → UnitArc E) (hA : ∀ n, A n = U n (responses σ r z A n)) :
    A = reconstruct z U := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [hA, responses_congr ih, reconstruct_eq z U n]

variable {X : Type*} [TopologicalSpace X] {z : X → ι → E}
  {A : X → ℕ → UnitArc E} {U : X → ℕ → Responses σ r E → UnitArc E}

theorem continuous_responses (σ : ι → Param) (r : ι → ℝ) (n : ℕ)
    (hz : ∀ j, Continuous (fun x => z x j))
    (hA : ∀ i < n, Continuous (fun x => A x i)) :
    Continuous (fun x => responses σ r (z x) (A x) n) := by
  apply continuous_pi
  intro j
  refine continuous_history (fun x => unpack_regular (A x)) n ?_ (hz j) (σ j) (r j)
  intro i hi
  simpa only [slice_unpack] using hA i hi

/-- Parameters need only range over the candidate box. `T i` can be the
tube where the local arc and the choice of section are continuous. -/
theorem continuous_reconstruct {N : ℕ} (T : ℕ → Set (X × Responses σ r E))
    (hz : ∀ j, Continuous (fun x => z x j))
    (hU : ∀ i < N, ContinuousOn (fun p : X × Responses σ r E => U p.1 i p.2) (T i))
    (hT : ∀ i < N, ∀ x, (x, responses σ r (z x) (reconstruct (z x) (U x)) i) ∈ T i) :
    (∀ i < N, Continuous (fun x => reconstruct (z x) (U x) i)) ∧
    (∀ i ≤ N, Continuous (fun x =>
      responses σ r (z x) (reconstruct (z x) (U x)) i)) := by
  let V := fun x => reconstruct (z x) (U x)
  have h : ∀ i < N, Continuous (fun x => V x i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hr := continuous_responses (A := V) σ r i hz
        (fun j hj => ih j hj (hj.trans hi))
      have hc := (hU i hi).comp_continuous (continuous_id.prodMk hr) (hT i hi)
      exact hc.congr fun x => (reconstruct_eq (z x) (U x) i).symm
  exact ⟨h, fun i hi => continuous_responses (A := V) σ r i hz
    (fun j hj => h j (hj.trans_le hi))⟩

end Kirchhoff.Weights.Cluster
