module

public import Damping.TransferSchedule
public import Unified.InverseReference

@[expose] public section

/-!
# The retained modal chart is the signed table of the inverse

This equality is pointwise, including the switch at the central
flight. The axis omitted from the input chart becomes the new
omitted axis at the output of the flight.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Cascade.EdgeTypes Kirchhoff.Weights.Inverse
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open scoped BoundedContinuousFunction

variable {p M : ℕ} [NeZero p] {a f g β E : ℝ}
    {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L}

omit [NeZero p] in
theorem read_pair (k : K p Bool) (w : Cut (r k) (t k))
    (hf : w.frame = CutFrame.frame (EdgeTypes.phase k))
    (q : Cut.Base (Axis k)) (x : ℤ →ᵇ Kirchhoff.Modal.Mark.Coords (r k)) (n : ℤ) (i : S k) :
    pairOf (cutState w q x n) (axes k (Restore.side n) i).val = x n i := by
  by_cases hn : 0 < n
  · rw [cutState,ite_eq_left hn,Restore.side,decide_eq_true hn]
    rw [pair_after q w (axes k true i).property,hf]
    exact congrArg (x n) ((CutFrame.axis _).symm_apply_apply i)
  · rw [cutState,ite_eq_right hn,Restore.side,decide_eq_false hn]
    exact pair_start q _ (axes k false i).property

omit [NeZero p] in
theorem read_omitted (k : K p Bool) (n : ℤ) :
    omitted (r k) (t k) n = EdgeTypes.pair k (Restore.side n) 0 := by
  by_cases hn : 0 < n
  · rw [omitted,ite_eq_left hn,Restore.side,decide_eq_true hn]
  · rw [omitted,ite_eq_right hn,Restore.side,decide_eq_false hn]

variable (cl : Clock Bool p M) (Z : Four m P)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (b : Values p)

theorem read_rate (ha : 0 < a) (e : Fin M) (n : ℤ) (i : cl.ambient e) :
    (rowAt cl Z hf b e.val n).h i = localFreq a f g b e.val (cl.axisLabel e i) := by
  refine Eq.trans ?_ (physical_frequency p cl.tag ha f g b e.val i)
  have he := frequency_eq ha f g b (atIndex p cl.tag e.val)
  rw [quad_index] at he
  exact congrFun he.symm i


theorem read_entry (e : Fin M) (i : cl.Time e) :
    (rowAt cl Z hf b e.val i.val).entry = cl.omitAxis e i :=
  read_omitted (cl.m.kind e) i.val

theorem read_exit (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    (rowAt cl Z hf b e.val i.val).exit = cl.omitAxis e k := by
  refine (read_omitted (cl.m.kind e) (i.val+1)).trans ?_
  rw [← hk]

theorem read_node (ha : 0 < a) (e : Fin M) (i : cl.Time e) (n : ℤ)
    (q : ℝ × ℝ) (j : cl.Axis e) :
    pairOf ((rowAt cl Z hf b e.val n).node q i.val) (cl.retain e i j) =
      signedTable cl.m b Z hf e i q j := by
  let k := atIndex p cl.tag e.val
  change _ = signedReference Z hf k (q,EdgeTypes.freq a f g b (atIndex p cl.tag e.val)) i.val j
  rw [frequency_eq ha,quad_index]
  exact read_pair k (signedCut P k) (hf _) (q,rates a f g (EdgeTypes.phase k)
    (Profile.factors b (e.val/4))) (signedReference Z hf k (q,rates a f g (EdgeTypes.phase k)
    (Profile.factors b (e.val/4)))) i.val j

theorem read_next (ha : 0 < a) (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1)
    (q : ℝ × ℝ) (j : cl.Axis e) :
    pairOf ((rowAt cl Z hf b e.val i.val).node q (i.val+1)) (cl.retain e k j) =
      signedTable cl.m b Z hf e k q j := by
  rw [← hk]
  exact read_node cl Z hf b ha e k i.val q j

end Damping.Transfer.Modal

