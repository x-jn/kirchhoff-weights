module

public import Unified.PacketFutureRead
public import Unified.PacketSampleSigned
public import Unified.PacketSampleView
public import Damping.TransferLaunch
public import Damping.TransferTimer
public import Unified.InverseIdealClock

@[expose] public section

/-!
# Recovering the signed row from the retained packet chart

A section may be read on either side of a switch. This construction
uses the side of the outgoing flight throughout.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Set Metric

variable {p M : ℕ} [NeZero p] {a f g β E D δ C T J : ℝ}
    {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P} {b : Values p}
    {Q : Set (ℝ × ℝ)} {cl : Clock Bool p M}

open Kirchhoff.Weights.Inverse
open MeasureTheory Kirchhoff.Weights.Cluster
namespace PacketSample

variable (s : PacketSample cl Z b Q)

def visitRow (e : Fin M) (i : cl.Time e) := rowAt cl Z s.frame b e.val i.val

theorem visit_active (e : Fin M) (i : cl.Time e) :
    activeAt e.val = Finset.univ.map (s.visitRow e i).place :=
  cl.axis_map e

theorem visit_entry (e : Fin M) (i : cl.Time e) :
    let w := s.visitRow e i
    w.place w.entry = cl.omitted (cl.stamp e i) := by
  dsimp only [visitRow]
  rw [read_entry]
  exact cl.axis_omit e i

theorem visit_exit (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    let w := s.visitRow e i
    w.place w.exit = cl.omitted (cl.stamp e k) := by
  dsimp only [visitRow]
  rw [read_exit cl Z s.frame b e hk]
  exact cl.axis_omit e k

theorem visit_rate (ha : 0 < a) (e : Fin M) (i : cl.Time e) {l : Kirchhoff.Cascade.Label}
    (hl : l ∈ activeAt e.val) :
    (s.visitRow e i).rate l = localFreq a f g b e.val l := by
  rw [s.visit_active e i] at hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hl
  rw [Row.rate_at]
  exact read_rate cl Z s.frame b ha e i.val j

variable {Ω : support M → Param} {r : support M → ℝ}
    {ν : ∀ l, Measure (Band (Ω l) (r l))} [∀ l, IsProbabilityMeasure (ν l)]
    (sys : cl.PacketSystem Ω r ν) (z : cl.Path) (κ : ℕ → Packets Ω r → ℝ)

theorem visit_chart (ha : 0 < a) (hY : s.Y = z.1) (hz : cl.Matches z)
    (e : Fin M) (i : cl.Time e) {l : Kirchhoff.Cascade.Label}
    (hl : l ∈ activeAt e.val) (hn : l ≠ cl.omitted (cl.stamp e i)) :
    let w := s.visitRow e i
    let q := (s.point e i).val
    Arcs.deviation (sys.sampleX z κ (cl.stamp e i)) (sys.sampleV z κ (cl.stamp e i))
      (w.y q) (w.v q) l ≤ s.gap e i := by
  intro w q
  obtain ⟨j,rfl⟩ := cl.label_covers e i hl hn
  have he : (w.y q (cl.label e i j) 0,w.v q (cl.label e i j) 0) = s.refState e i j := by
    rw [← cl.axis_retain]
    refine (congrArg₂ Prod.mk (w.y_zero q (cl.retain e i j))
      (w.v_zero q (cl.retain e i j))).trans ?_
    exact read_node cl Z s.frame b ha e i i.val q j
  have h := sys.sample_active z κ hz e i j
  rw [← hY] at h
  exact (congrArg₂ (fun x y : ℝ × ℝ => ‖x-y‖) h he).trans_le
    (norm_le_pi_norm (s.Y e i - s.refState e i) j)


theorem visit_regular (hc : Calibrated Z δ D C T J)
    (hQ : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    (s.visitRow e i).Regular Q C T J (C⁻¹*δ/2) D δ := by
  have h := calendar_regular cl s.frame hc.room hc.margin hQ hz (cl.stamp e i)
  rw [calendar_at cl s.frame Z b e hk] at h
  exact h

theorem visit_inside {τ : ℕ → ℝ} {d : ℝ}
    (hc : Calibrated Z δ D C T J) (ha : 0 < a)
    (hQ : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hτ : cl.Centers P b s.frame τ)
    (hJ : ∀ q ∈ Q, J * dist q (β,E) ≤ d)
    (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    (s.visitRow e i).time (s.point e i) ∈
      Icc (τ (cl.stamp e i) - d) (τ (cl.stamp e i) + d) := by
  have h := (timer_lip cl s.frame hc hz (cl.stamp e i)
    (hQ (s.area e i))).trans (hJ _ (s.area e i))
  rw [calendar_at cl s.frame Z b e hk,timer_at cl s.frame hc.room ha hz e hk,
    ← hτ e i k hk] at h
  rw [abs_le] at h
  exact ⟨by change _ ≤ (rowAt _ _ _ _ _ _).time (s.params e i); linarith,
    by change (rowAt _ _ _ _ _ _).time (s.params e i) ≤ _; linarith⟩

end PacketSample
end Damping.Transfer.Modal
