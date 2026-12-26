module

public import Damping.TransferSigned
public import Unified.RestoreAxes
public import Weights.InverseBranch

@[expose] public section

/-!
# Reading the frozen rows in the common chronological clock

The integer on a cut is obtained by subtracting the incoming wait
and the time of the first node. The branch tag need not be periodic.
Only the four frequency factors repeat.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Cascade.EdgeTypes Kirchhoff.Weights.Inverse
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified.Stage.Restore
open Set Metric

variable {p M : ℕ} [NeZero p] {a f g β E D δ C T J : ℝ}
    {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P} {b : Values p}
    {Q : Set (ℝ × ℝ)} {F : Trace Kirchhoff.Cascade.Label} {q t : ℕ → Q} {x v : ℕ → ℝ}

theorem quad_index (b : Values p) (tag : ℕ → Bool) (l : ℕ) :
    Kirchhoff.Weights.Inverse.quad b (atIndex p tag l) = Profile.factors b (l/4) := by
  have h (n : ℕ) : Profile.factors b ((l%(4*p) + (4*p)*n)/4) =
      Profile.factors b (l%(4*p)/4) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,show (l%(4*p) + 4*p*n + 4*p)/4 =
        (l%(4*p) + 4*p*n)/4+p by omega,factors_period,ih]
  simpa only [Kirchhoff.Weights.Inverse.quad,atIndex,Fin.val_ofNat,Nat.mod_add_div] using (h (l/(4*p))).symm

def rowAt (cl : Clock Bool p M) (Z : Four m P)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (b : Values p) (l : ℕ) (i : ℤ) :
    Row Kirchhoff.Cascade.Label :=
  let k := atIndex p cl.tag l
  fromCut Z (EdgeTypes.phase k) (Profile.factors b (l/4)) (Kirchhoff.Unified.Stage.Restore.physical p cl.tag l)
    (edgeSign_unit k) (edgeSign_first k false) (edgeSign_first k true)
    (frame_norm P hf _) i

def calendar (cl : Clock Bool p M) (Z : Four m P)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (b : Values p) (u : ℕ) : Row Kirchhoff.Cascade.Label :=
  rowAt cl Z hf b (cl.owner u) (stamp cl.short cl.long cl.out (cl.owner u) u)

variable (cl : Clock Bool p M) (hf : ∀ u, (P u).b.frame = CutFrame.frame u)

theorem calendar_at (Z : Four m P) (b : Values p) (e : Fin M) {i k : cl.Time e}
    (hi : k.val = i.val+1) :
    calendar cl Z hf b (cl.stamp e i) = rowAt cl Z hf b e.val i.val := by
  rw [calendar,cl.owner_eq (cl.stamp_mem e i).1 (cl.stamp_lt hi)]
  congr 1
  rw [stamp,flight,cl.stamp_eq]
  change (↑(cl.center e.val + (i.val + ↑(cl.m.left e)).toNat) : ℤ) -
    ↑(cl.center e.val + cl.m.left e) = i.val
  have := i.property.1
  omega


theorem calendar_regular (h : Room Z δ D) (hr : Reserve P δ D C T J)
    (hq : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ) (u : ℕ) :
    (calendar cl Z hf b u).Regular Q C T J (C⁻¹*δ/2) D δ :=
  let k := atIndex p cl.tag (cl.owner u)
  fromCut_regular h hr hq (EdgeTypes.phase k) (hz (cl.owner u/4))
    (Kirchhoff.Unified.Stage.Restore.physical p cl.tag (cl.owner u)) (edgeSign_unit k)
    (edgeSign_first k false) (edgeSign_first k true) (frame_norm P hf _)
    (stamp cl.short cl.long cl.out (cl.owner u) u)

theorem calendar_signed (h : Room Z δ D) (hq : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ) (u : ℕ)
    (ha : F.active u = activeAt (cl.owner u)) :
    let d := EdgeTypes.phase (atIndex p cl.tag (cl.owner u))
    let w := ((q u).val,rates a f g d (Profile.factors b (cl.owner u/4)))
    let n := stamp cl.short cl.long cl.out (cl.owner u) u
    Signed F (guide (calendar cl Z hf b) q t x v δ) u (P d).b (Cut.tag n) (w,(Z d).x w n) := by
  let k := atIndex p cl.tag (cl.owner u)
  exact fromCut_signed h hq (EdgeTypes.phase k) (hz (cl.owner u/4))
    (Kirchhoff.Unified.Stage.Restore.physical p cl.tag (cl.owner u)) (edgeSign_unit k)
    (edgeSign_first k false) (edgeSign_first k true) (frame_norm P hf _)
    (stamp cl.short cl.long cl.out (cl.owner u) u) (ha.trans (physical_map p cl.tag _)) rfl

theorem calendar_native (h : Room Z δ D) (hq : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ) (ha : ∀ u, F.active u = activeAt (cl.owner u)) :
    Native F (guide (calendar cl Z hf b) q t x v δ) Z cl.short cl.long cl.out
      (Profile.factors b) δ cl.N := by
  refine ⟨hq,hz,?_⟩
  intro j d u _ h₀ h₁
  have hh := calendar_signed cl hf (q := q) (t := t) (x := x) (v := v) h hq hz u (ha u)
  have hd : Fin.ofNat 4 (4*j+d.val) = d := Fin.ext (by rw [Fin.val_ofNat]; omega)
  rw [cl.owner_eq h₀ h₁,phase_index,hd,show (4*j+d.val)/4 = j by omega] at hh
  exact hh

end Damping.Transfer.Modal

