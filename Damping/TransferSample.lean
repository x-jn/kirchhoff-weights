module

public import Damping.TransferIndex
public import Damping.TransferChart
public import Damping.SparseTrace

@[expose] public section

/-!
# A frozen comparison guide on a matching trial

The deviations are the actual chart norms against the reference
chosen by the moving parameter, with the output read in the same
edge even at a seam.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Sparse Metric

variable {p M : ℕ} [NeZero p] {a f g β E D δ C T J : ℝ}
    {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P} {b : Values p}
    {Q : Set (ℝ × ℝ)} {cl : Clock Bool p M}

structure Sample (cl : Clock Bool p M) (Z : Four m P) (b : Values p) (Q : Set (ℝ × ℝ)) where
  frame : ∀ u, (P u).b.frame = CutFrame.frame u
  z : cl.Path
  matchPoint : cl.Matches z
  nominal : (β,E) ∈ Q
  area : ∀ e i, cl.parameters β 1 z e i ∈ Q

namespace Sample

variable (s : Sample cl Z b Q)

def point (e : Fin M) (i : cl.Time e) : Q :=
  ⟨cl.parameters β 1 s.z e i,s.area e i⟩

def refState : cl.State :=
  fun e i => signedTable cl.m b Z s.frame e i (cl.parameters β 1 s.z e i)

def gap (e : Fin M) (i : cl.Time e) := ‖s.z.1 e i - s.refState e i‖

def q := sourceAt cl s.point ⟨(β,E),s.nominal⟩

def t := targetAt cl s.point ⟨(β,E),s.nominal⟩

def x := collect cl (fun e i _ => s.gap e i) 0

def v := collect cl (fun e _ i => s.gap e i) 0

def rows := calendar cl Z s.frame b

def model (δ : ℝ) := guide s.rows s.q s.t s.x s.v δ

theorem terminal (j : ℕ) (hj : j+1 = cl.N) :
    (s.model δ).arrive j = (s.model δ).source j ∧
      (s.model δ).source (j+1) = (s.model δ).source j :=
  terminal_at cl s.point _ hj

theorem deviations (e : Fin M) (i k : cl.Time e) (hk : k.val = i.val+1) :
    (s.model δ).deviation (cl.stamp e i) ≤ ‖s.z.1 e i - s.refState e i‖ ∧
    (s.model δ).targetError (cl.stamp e i) ≤ ‖s.z.1 e k - s.refState e k‖ :=
  ⟨le_of_eq (collect_at cl (fun e i _ => s.gap e i) 0 e hk),
    le_of_eq (collect_at cl (fun e _ i => s.gap e i) 0 e hk)⟩


theorem q_at (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    s.q (cl.stamp e i) = s.point e i := source_at cl _ _ e hk

theorem t_at (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1)
    (hj : cl.stamp e i+1 < cl.N) :
    s.t (cl.stamp e i) = s.point e k := target_at cl _ _ e hk hj

theorem x_at (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    s.x (cl.stamp e i) = s.gap e i := collect_at cl (fun e i _ => s.gap e i) 0 e hk

theorem v_at (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    s.v (cl.stamp e i) = s.gap e k := collect_at cl (fun e _ i => s.gap e i) 0 e hk

theorem rows_at (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    s.rows (cl.stamp e i) = rowAt cl Z s.frame b e.val i.val :=
  calendar_at cl s.frame Z b e hk

theorem regular (h : Room Z δ D) (hr : Reserve P δ D C T J)
    (hq : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ) (u : ℕ) :
    (s.rows u).Regular Q C T J (C⁻¹*δ/2) D δ :=
  calendar_regular cl s.frame h hr hq hz u

theorem native (h : Room Z δ D) (hq : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (ω : Kirchhoff.Cascade.Label → ℝ) (γ : ℝ → ℝ) (Y : Run) :
    Native (runTrace cl β ω γ Y) (s.model δ) Z cl.short cl.long cl.out
      (Profile.factors b) δ cl.N :=
  calendar_native cl s.frame h hq hz (fun _ => rfl)

end Sample
end Damping.Transfer.Modal

