module

public import Weights.CutMovingFamily
public import Weights.CutParameters
public import Kirchhoff.Cascade.EdgeSignedCut

@[expose] public section

/-!
# Signed marks at a moving effective parameter

The nominal key selects a chart once and for all. The actual key sets
its two frequency parameters. At each common mark both keys agree on
the two incident edges, and so does the reflection.
-/

noncomputable section
namespace Kirchhoff.Weights.Inverse

open Modal Modal.Mark Cascade Cascade.Factors Cascade.MarkTemplates Cascade.EdgeTypes CutReference

variable {p : ℕ} {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ}
    (m : MovingMarks β E B V y T) (P : CutAssembly.System a f g β E y T)

abbrev centerRates (a f g : ℝ) (k : K p Bool) : Axis k → ℝ :=
  CutReference.nominalRates a f g (EdgeTypes.phase k)

def movingPoint (k : K p Bool) (d : Bool) (w : Cut.Base (Axis k)) : Point :=
  let z := normalized a (EdgeTypes.phase k) (pair k) d w
  let h := anchor a (EdgeTypes.phase k) (pair k) d (centerRates a f g k)
  (z,read 0 (reflectPairs (markSign (signs P) k d) (m.state h z)))

def signedLeft (k : K p Bool) (w : Cut.Base (Axis k)) : Coords (r k) :=
  (P (EdgeTypes.phase k)).b.coordSign (edgeSign k) false
    (m.left (P (EdgeTypes.phase k)) (centerRates a f g k) w)

def signedRight (k : K p Bool) (w : Cut.Base (Axis k)) : Coords (r k) :=
  (P (EdgeTypes.phase k)).b.coordSign (edgeSign k) true
    (m.right (P (EdgeTypes.phase k)) (centerRates a f g k) w)

theorem moving_read (k : K p Bool) (d : Bool) (w : Cut.Base (Axis k)) :
    signedCoords (pair k d 0) (edgeSign k)
      (m.coord a (EdgeTypes.phase k) (pair k) (P (EdgeTypes.phase k)).v d
        (centerRates a f g k) w) =
      includeCoords (pair k d) 0 (movingPoint m P k d w).2 := by
  have hr (z : State (Axis k)) :
      signedCoords (pair k d 0) (edgeSign k) (read (pair k d 0) z) =
        read (pair k d 0) (reflectPairs (edgeSign k) z) := rfl
  rw [MovingMarks.coord,hr,MovingMarks.pointAt,← liftState_reflect,← reflect_mul,read_liftState]
  rfl

theorem signedLeft_eq (k : K p Bool) (w : Cut.Base (Axis k)) :
    signedLeft m P k w = included k (movingPoint m P k false w) :=
  moving_read m P k false w

theorem signedRight_eq (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (k : K p Bool) (w : Cut.Base (Axis k)) :
    signedRight m P k w = included k (movingPoint m P k true w) := by
  rw [signedRight,Cut.coordSign_right,MovingMarks.right,ContinuousLinearEquiv.symm_apply_apply]
  refine (congrArg (P (EdgeTypes.phase k)).b.frame (moving_read m P k true w)).trans ?_
  rw [hf]
  exact CutFrame.frame_include (EdgeTypes.phase k) _

variable [NeZero p] (b : Values p)

theorem moving_join (ha : 0 < a) (hf : ∀ u d, signs P u d 0 = 1)
    (n : ℕ) (q : ℝ × ℝ) :
    let k := atIndex p (tags (signs P)) n
    let k' := atIndex p (tags (signs P)) (n+1)
    movingPoint m P k true (q,EdgeTypes.freq a f g b k) =
      movingPoint m P k' false (q,EdgeTypes.freq a f g b k') := by
  let k := atIndex p (tags (signs P)) n
  let k' := atIndex p (tags (signs P)) (n+1)
  have hk : key a true (data a f g b k) = key a false (data a f g b k') :=
    key_adjacent ha f g b (tags (signs P)) n
  have hi : MarkTemplates.phase true (EdgeTypes.phase k) =
      MarkTemplates.phase false (EdgeTypes.phase k') := congrArg Prod.fst hk
  have hn : normalized a (EdgeTypes.phase k) (pair k) true (q,EdgeTypes.freq a f g b k) =
      normalized a (EdgeTypes.phase k') (pair k') false (q,EdgeTypes.freq a f g b k') := by
    simp only [normalized,anchor,edge_of_freq b ha,hk]
  have hx : anchor a (EdgeTypes.phase k) (pair k) true (centerRates a f g k) =
      anchor a (EdgeTypes.phase k') (pair k') false (centerRates a f g k') := by
    rw [centerRates,centerRates,anchor_key ha,anchor_key ha,hi]
  have hs : markSign (signs P) k true = markSign (signs P) k' false :=
    markSign_adjacent p (signs_unit P) hf n
  change movingPoint m P k true (q,EdgeTypes.freq a f g b k) =
    movingPoint m P k' false (q,EdgeTypes.freq a f g b k')
  simp only [movingPoint,hs,hx,hn]

end Kirchhoff.Weights.Inverse
