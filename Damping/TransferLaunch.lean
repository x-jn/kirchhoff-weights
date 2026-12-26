module

public import Damping.TransferSample
public import Damping.TransferRecord
public import Damping.TransferRounding
public import Damping.SparseChange

@[expose] public section

/-!
# Initial and closing readings of each physical segment

The next launch has no dynamical matching assumption. It is an
arbitrary point of the same chart box. The signed low velocity needed
for the comparison is deduced directly from the margin at that point.
-/

noncomputable section
namespace Damping.Transfer.Modal.Sample

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Sparse Damping.Waits

variable {p M : ℕ} [NeZero p] {a f g β E R C J : ℝ}
    {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P} {b : Values p}
    {Q : Set (ℝ × ℝ)} {cl : Clock Bool p M}
    {ω : Kirchhoff.Cascade.Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ} {Y : Run}

variable (s : Sample cl Z b Q)
    (h : cl.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) 1 s.z Y)
include h

theorem low (e : Fin M) (i : cl.Time e) (hi : cl.stamp e i < cl.N) :
    let u := cl.stamp e i
    let j := cl.axisLabel e (cl.omitAxis e i)
    (Y.x u j 0,Y.v u j 0) = (0, Real.sqrt (cl.margin β s.z u)) := by
  intro u j
  rw [(h u hi).2 j (cl.axis_mem e _)]
  dsimp only [u,j]
  rw [cl.axis_omit,cl.state_low,Pi.one_apply,one_mul]

theorem retained (ha : 0 < a) (e : Fin M) (i : cl.Time e) (hi : cl.stamp e i < cl.N)
    (n : ℤ) (j : cl.ambient e) (hj : j ≠ cl.omitAxis e i) :
    let u := cl.stamp e i
    let l := cl.axisLabel e j
    ‖(Y.x u l 0,Y.v u l 0) - pairOf ((rowAt cl Z s.frame b e.val n).node (s.point e i) i.val) j‖ ≤
      s.gap e i := by
  obtain ⟨j,rfl⟩ := cl.retain_onto e i hj
  have hx' := (h _ hi).2 _ (cl.axis_mem e (cl.retain e i j))
  have hs := hx'.trans ((congrArg (cl.state β 1 s.z (cl.stamp e i)) (cl.axis_retain e i j)).trans
    (cl.state_active _ _ s.matchPoint e i j))
  have hp := read_node cl Z s.frame b ha e i n (s.point e i) j
  exact (congrArg₂ (fun x y : ℝ × ℝ => ‖x-y‖) hs hp).trans_le
    (norm_le_pi_norm (s.z.1 e i - s.refState e i) j)


theorem entry (hs : Schedule a R U cl.short cl.long)
    (hJ : 0 ≤ J) (ho : ∀ l, |ω l - R * Ω a f g b l| ≤ J)
    (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    let u := cl.stamp e i
    Entry (s.rows u) (runTrace cl β ω γ Y) u (s.q u) a R J (s.x u) U cl.short cl.long cl.out := by
  dsimp only
  rw [s.rows_at e hk,s.q_at e hk,s.x_at e hk]
  have hu := cl.source_lt e hk
  have he := cl.owner_eq (cl.stamp_mem e i).1 (cl.stamp_lt hk)
  have hl := s.low h e i hu
  have hc := read_entry cl Z s.frame b e i
  refine ⟨?_,(runTrace_parameter h he (show cl.stamp e i = cl.stamp e i from rfl) hu).symm,
    norm_nonneg _,?_,?_,?_,?_⟩
  · change activeAt (cl.owner (cl.stamp e i)) = _
    rw [he]
    exact cl.axis_map e
  · rw [hc]
    exact congrArg Prod.fst hl
  · rw [hc]
    exact (Real.sqrt_nonneg _).trans_eq (congrArg Prod.snd hl).symm
  · intro j hj
    exact s.retained h hs.apos e i hu i.val j (fun h => hj (h.trans hc.symm))
  · intro j
    rw [radius,nodeGen_of_edge _ _ _ (cl.stamp_mem e i).1 (cl.stamp_lt hk)]
    exact (congrArg (fun w => |relative a R (e.val/4) ω (cl.axisLabel e j)-w|)
      (read_rate cl Z s.frame b hs.apos e i.val j)).trans_le
        (relative_error hs hJ ho e.val (cl.axisLabel e j))

theorem exit (ha : 0 < a)
    (hm : ∀ u < cl.N, 1 ≤ C * Real.sqrt (cl.margin β s.z u))
    (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) (hu : cl.stamp e i+1 < cl.N) :
    let u := cl.stamp e i
    Exit (s.rows u) (runTrace cl β ω γ Y) u (s.t u) C (s.v u) := by
  dsimp only
  rw [s.rows_at e hk,s.t_at e hk hu,s.v_at e hk]
  have he := cl.owner_eq (cl.stamp_mem e i).1 (cl.stamp_lt hk)
  have ht := cl.stamp_succ e hk
  have hu' := ht.trans_lt hu
  have hl := s.low h e k hu'
  have hc := read_exit cl Z s.frame b e hk
  refine ⟨(runTrace_parameter h he ht hu).symm,?_,?_,?_⟩
  · rw [hc,← ht]
    exact congrArg Prod.fst hl
  · rw [hc,← ht]
    exact (hm _ hu').trans_eq (congrArg (C * ·) (congrArg Prod.snd hl).symm)
  · intro j hj
    have hx := s.retained h ha e k hu' i.val j (fun h => hj (h.trans hc.symm))
    dsimp only at hx
    erw [ht,hk] at hx
    exact hx

end Damping.Transfer.Modal.Sample

