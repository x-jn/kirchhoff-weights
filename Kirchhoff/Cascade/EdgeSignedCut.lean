module

public import Kirchhoff.Cascade.EdgeSigns
public import Kirchhoff.Cascade.SignedCut
public import Kirchhoff.Cascade.CutSigns
public import Kirchhoff.Cascade.CutSelection

@[expose] public section

/-!
# Signed cut profiles at the chosen periodic frequencies

Both sign types are defined once for every residue. On the chronological
subsequence they reproduce the same signed, oriented state at a common
mark. The identification is in the supported coordinates only.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Modal Modal.Mark Factors MarkTemplates BoundedContinuousFunction
open Filter Set
open scoped Topology

variable {p : ℕ} {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}
    (P : CutAssembly.System a f g β E y T)

/-- Each sign tag acts on all three physical branches of a cut. -/
def signedCut (k : K p Bool) : Cut (r k) (t k) :=
  (P (phase k)).b.signed (edgeSign_unit k) (edgeSign_first k false) (edgeSign_first k true)

theorem signed_frame (hframe : ∀ u, (P u).b.frame = CutFrame.frame u)
    (k : K p Bool) : (signedCut P k).frame = CutFrame.frame (phase k) :=
  hframe (phase k)

theorem frame_norm (hframe : ∀ u, (P u).b.frame = CutFrame.frame u) (u : Fin 4)
    (z : Coords (CutFrame.k u)) : ‖(P u).b.frame z‖ = ‖z‖ := by
  rw [hframe]
  exact CutFrame.norm_transport (CutFrame.axis u) z

variable [NeZero p] (b : Values p)

def signedPath (hframe : ∀ u, (P u).b.frame = CutFrame.frame u) (k : K p Bool) :
    ℤ →ᵇ Coords (r k) :=
  (P (phase k)).b.signedPath (edgeSign_unit k) (frame_norm P hframe (phase k))
    ((P (phase k)).x (freq a f g b k))


/-- The supported point is recorded in its own normalized clock. -/
def endKey (a f g : ℝ) (b : Values p) (k : K p Bool) (d : Bool) : Key :=
  key a d (data a f g b k)

def clock (a : ℝ) (k : K p Bool) (d : Bool) : ℝ := a ^ offset d (phase k)

def point (β E a f g : ℝ) (b : Values p) (y : Key → Pair) (k : K p Bool) (d : Bool) : Point :=
  let u := endKey a f g b k d
  atSection β E u.2 (y u)

def branch (a f g : ℝ) (b : Values p) (B : Fin 4 → Return) (k : K p Bool) (d : Bool) : Return :=
  B (endKey a f g b k d).1

/-- The sign on the retained G pair. -/
def ε (k : K p Bool) (d : Bool) : ℝ := markSign (signs P) k d 1

omit [NeZero p] in
theorem ε_unit (k : K p Bool) (d : Bool) : ε P k d ^ 2 = 1 :=
  markSign_unit (signs_unit P) _ _ _

theorem point_pair (ha : 0 < a) (k : K p Bool) (d : Bool) (i : Fin 2) :
    freq a f g b k (pair k d i) = clock a k d * (point β E a f g b y k d).1.2 i := by
  rw [freq_pair ha]
  change _ = a ^ offset d (phase k) *
    ((a ^ offset d (phase k))⁻¹ * endpoint d (data a f g b k) i)
  rw [mul_inv_cancel_left₀ (pow_pos ha _).ne']

theorem point_join (ha : 0 < a) (tag : ℕ → Bool) (m : ℕ) :
    point β E a f g b y (atIndex p tag m) true =
      point β E a f g b y (atIndex p tag (m+1)) false := by
  simp only [point, endKey, key_adjacent ha]

theorem signed_point_join (ha : 0 < a) (hf : ∀ u d, signs P u d 0 = 1) (m : ℕ) :
    let z := fun k d => signedPoint (ε P k d) (point β E a f g b y k d)
    z (atIndex p (tags (signs P)) m) true =
      z (atIndex p (tags (signs P)) (m+1)) false := by
  simp only [ε, markSign_adjacent p (signs_unit P) hf, point_join b ha]

theorem edge_of_freq (ha : 0 < a) (k : K p Bool) :
    Cut.edge (phase k) (pair k) (freq a f g b k) = data a f g b k := by
  exact Prod.ext rfl (Prod.ext
    (Prod.ext (freq_pair ha f g b k false 0) (freq_pair ha f g b k false 1))
    (Prod.ext (freq_pair ha f g b k true 0) (freq_pair ha f g b k true 1)))

private theorem start_pos {ι : Type} [Fintype ι] [DecidableEq ι] {i : ι} {q : Params i}
    (hp : q ∈ admissible i) : 0 < (start q).2 i :=
  (lift_mem_section (show q.2 ∈ Modal.Mark.domain q.1.1.1 q.1.1.2 i from hp)).2.1

omit [NeZero p] in
/-- The omitted oscillator has positive velocity on both sections. -/
theorem signs_first (ha : 0 < a)
    (hsec : ∀ u, y (key a false (Profile.nominal a f g u)) ∈ sectionSet β E 0)
    (u : Fin 4) (d : Bool) : signs P u d 0 = 1 := by
  let h := CutAssembly.nominalRates a f g u
  have hh : h ∈ (P u).W := (CutAssembly.nominal_mem P u).2
  have hC := (P u).continued h hh
  obtain ⟨hl, hu, _, _⟩ := (P u).marks h hh
  have hp : 0 < (Cut.markedState a u (CutAssembly.pair u) y (P u).v d h).2
      (CutAssembly.pair u d 0) := by
    cases d
    · rw [← hl]
      exact start_pos ((P u).b.left.valid hC.first.mem.1)
    · rw [← hu]
      exact start_pos ((P u).b.right.valid hC.last.mem.1)
  have hy : 0 < (y (key a d (Cut.edge u (CutAssembly.pair u) h))).2 0 := by
    rw [CutAssembly.edge_nominalRates]
    cases d
    · exact (hsec u).2.1
    · rw [key_nominal ha]
      exact (hsec _).2.1
  change (P u).v d 0 = 1
  rcases sq_eq_one_iff.mp ((P u).signs d 0) with h|h
  · exact h
  simp only [Cut.markedState, liftState_snd, signedState, reflectPairs, h, neg_one_mul] at hp
  exact False.elim ((neg_neg_of_pos hy).not_ge hp.le)


theorem signed_read (ha : 0 < a) (k : K p Bool) (d : Bool) :
    signedCoords (pair k d 0) (edgeSign k)
      (read (pair k d 0)
        (Cut.markedState a (phase k) (pair k) y (signs P (phase k)) d (freq a f g b k))) =
      ε P k d • includeCoords (pair k d) 0 (point β E a f g b y k d).2 := by
  have hr (z : State (Axis k)) :
      signedCoords (pair k d 0) (edgeSign k) (read (pair k d 0) z) =
        read (pair k d 0) (reflectPairs (edgeSign k) z) := rfl
  rw [hr, Cut.markedState, edge_of_freq b ha, signedState, ← liftState_reflect, ← reflect_mul,
    read_liftState, ← map_smul]
  congr 1
  funext i
  rw [free_unique i]
  rfl

theorem signed_windows (ha : 0 < a)
    (hb : ∀ m, edgeData a f g b m ∈ CutAssembly.U P) (k : K p Bool) :
    T (endKey a f g b k false) / clock a k false ∈ (signedCut P k).left.window ∧
    T (endKey a f g b k true) / clock a k true ∈ (signedCut P k).right.window := by
  have hh : freq a f g b k ∈ (P (phase k)).W := (hb k.1.val).2
  have hC := (P (phase k)).continued _ hh
  obtain ⟨_, _, hl, hu⟩ := (P (phase k)).marks _ hh
  have he : Cut.edge (phase k) (CutAssembly.pair (phase k)) (freq a f g b k) =
      data a f g b k := edge_of_freq b ha k
  rw [Cut.markedTime, he] at hl hu
  constructor
  · change duration a T false (data a f g b k) ∈ (P (phase k)).b.left.window
    rw [← hl]
    exact (P (phase k)).b.left.time_mem _ hC.first.mem.1
  · change duration a T true (data a f g b k) ∈ (P (phase k)).b.right.window
    rw [← hu]
    exact (P (phase k)).b.right.time_mem _ hC.last.mem.1


theorem signed_left (ha : 0 < a) (k : K p Bool) :
    (P (phase k)).b.coordSign (edgeSign k) false
      (Cut.markedLeft a (phase k) (CutAssembly.pair (phase k)) y (P (phase k)).v
        (freq a f g b k)) =
      ε P k false • included k (point β E a f g b y k false) :=
  signed_read P b ha k false

theorem signed_right (ha : 0 < a) (hframe : ∀ u, (P u).b.frame = CutFrame.frame u)
    (k : K p Bool) :
    (P (phase k)).b.coordSign (edgeSign k) true
      ((P (phase k)).b.markedRight a (phase k) (CutAssembly.pair (phase k)) y
        (P (phase k)).v (freq a f g b k)) =
      ε P k true • included k (point β E a f g b y k true) := by
  rw [Cut.coordSign_right, Cut.markedRight, ContinuousLinearEquiv.symm_apply_apply]
  have hs := congrArg (P (phase k)).b.frame (signed_read P b ha k true)
  refine hs.trans ?_
  rw [map_smul, hframe]
  exact congrArg (ε P k true • ·) (CutFrame.frame_include (phase k) _)


/-- The signed connection at the chosen rates, with both limits in the
source frame. Its estimates and inverse bound are unchanged. -/
theorem signed_continued (ha : 0 < a)
    (hb : ∀ m, edgeData a f g b m ∈ CutAssembly.U P)
    (hframe : ∀ u, (P u).b.frame = CutFrame.frame u) (k : K p Bool) :
    (signedCut P k).Continued (P (phase k)).μ (P (phase k)).C (P (phase k)).K
      (Cut.params β E (freq a f g b k)) (signedPath P b hframe k)
      (ε P k false • included k (point β E a f g b y k false))
      (ε P k true • included k (point β E a f g b y k true)) := by
  have hh : freq a f g b k ∈ (P (phase k)).W := (hb k.1.val).2
  rw [← signed_left P b ha k, ← signed_right P b ha hframe k]
  exact ((P (phase k)).continued _ hh).signed (edgeSign_unit k)
    (edgeSign_first k false) (edgeSign_first k true) (frame_norm P hframe (phase k))

end Kirchhoff.Cascade.EdgeTypes
