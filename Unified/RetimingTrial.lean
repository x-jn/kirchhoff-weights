module

public import Unified.RetimingClock
public import Damping.TransferTrial

@[expose] public section

/-!
# Modal observations on the old chain

The trace may be given a different active set beyond the old cutoff.
Every modal hypothesis up to that cutoff survives, including both
long-half comparisons and the common identity extension of the
reduced transfer matrix.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade
open Damping.Transfer.Modal (Trace Guide Trial Long)
open Damping.Waits (nodeGen)

variable {σ : Type} {p M : ℕ} {c c' : Clock σ p M} (h : Retiming c c')
    {Q : Set (ℝ × ℝ)} {F : Trace Label} {A : ℕ → Finset Label}
    {X : Guide Label Q} {P : Weights.Old.Reference Q}
    {a R b L C T m J B ε κ Y r : ℝ} {V : ℕ → ℝ} {s : ℕ}

def activate (F : Trace Label) (A : ℕ → Finset Label) : Trace Label := {F with active := A}

include h

theorem valid (ha : ∀ s < c.N, A s = F.active s)
    (hv : F.Valid a R b L C T ε V c.short c.long c.out c.N) :
    (activate F A).Valid a R b L C T ε V c'.short c'.long c'.out c'.N := by
  rw [h.N]
  refine ⟨?_, ?_, ?_, hv.times, ?_, hv.energy, ?_, ?_, hv.size, hv.small, hv.margin, hv.nonneg⟩
  · intro s hs
    rw [h.generation hs.le]
    simp only [activate, ha s hs, ← h.short, ← h.long]
    exact hv.box s hs
  · intro s hs
    simp only [activate, ha s hs]
    exact hv.active s hs
  · intro s hs
    simp only [activate, ha s hs]
    exact hv.card s hs
  · intro s hs
    rw [h.generation hs.le]
    exact hv.sol s hs
  · intro s hs
    simp only [Trace.N4, activate, ha s hs]
    exact hv.initial s hs
  · intro s hs
    simp only [Trace.N4, activate, ha s (Nat.lt_of_succ_lt hs)]
    exact hv.target s hs

theorem step (ha : A s = F.active s) (hs : s < c.N)
    (hx : X.AtStep F a R C J T m V c.short c.long c.out c.N s) :
    X.AtStep (activate F A) a R C J T m V c'.short c'.long c'.out c'.N s := by
  rw [h.N]
  refine ⟨?_, ?_, hx.nonneg, hx.next, ?_, ?_, ?_, ?_, ?_,
    hx.idealHit, hx.prescribed, hx.orientation, ?_, ?_⟩
  · simp only [Trace.param, Trace.passive, activate, ha]
    exact hx.source
  · simp only [Trace.param, Trace.passive, activate, ha]
    exact hx.target
  · simp only [activate, ha]
    exact hx.low
  · simp only [activate, ha]
    exact hx.ideal
  · simp only [activate, ha]
    exact hx.initial
  · simp only [activate, ha, Stage.radius, h.generation hs.le]
    exact hx.rounded
  · rw [h.generation hs.le]
    exact hx.actualHit
  · simp only [activate, ha]
    exact hx.targetChart
  · simp only [activate, ha]
    exact hx.smooth

theorem trial (ha : ∀ s < c.N, A s = F.active s)
    (ht : Trial F X a R b L C T m J B ε κ V c.short c.long c.out c.N) :
    Trial (activate F A) X a R b L C T m J B ε κ V c'.short c'.long c'.out c'.N := by
  refine ⟨h.valid ha ht.valid, fun s hs => h.step (ha s (hs.trans_eq h.N))
    (hs.trans_eq h.N) (ht.step s (hs.trans_eq h.N)), fun s hs => ht.floor s (hs.trans_eq h.N), ?_⟩
  rw [h.N]
  refine le_trans (le_of_eq ?_) ht.tame
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Guide.error, Guide.error, Stage.radius, Stage.radius, h.generation (Finset.mem_range.mp hs).le]

theorem covers (ha : ∀ s < c.N, A s = F.active s)
    (ht : Long F X P c.short c.long c.out Y r c.N) :
    Long (activate F A) X P c'.short c'.long c'.out Y r c'.N := by
  constructor
  · intro j u hu hl hh
    have hs := hu.trans_eq h.N
    change c'.center (4*j) ≤ u at hl
    have hj : 4*j < M := c'.strict.lt_iff_lt.mp (hl.trans_lt hu)
    change u < c'.center (4*j) + c'.out (4*j) at hh
    rw [h.center hj.le] at hl hh
    rw [← h.out _ hj] at hh
    have hi := ht.outgoing j u hs hl hh
    simp only [Damping.Transfer.layout, Guide.period, activate, ha u hs]
    change Weights.Old.Period.Close _ _ (Y * r ^ (c'.center (4*j) + c'.out (4*j) - u))
    rw [h.center hj.le, ← h.out _ hj]
    exact hi
  · intro j u hu hl hh
    have hs := hu.trans_eq h.N
    change c'.center (4*j+3) + c'.out (4*j+3) + 1 ≤ u at hl
    have hj : 4*j+3 < M := c'.strict.lt_iff_lt.mp
      (((Nat.le_add_right _ _).trans (Nat.le_succ _)).trans hl |>.trans_lt hu)
    change u < c'.center (4*(j+1)) at hh
    rw [h.center hj.le, ← h.out _ hj] at hl
    rw [h.center (show 4*(j+1) ≤ M by omega)] at hh
    have hi := ht.incoming j u hs hl hh
    simp only [Damping.Transfer.layout, Guide.period, activate, ha u hs]
    change Weights.Old.Period.Close _ _ (Y * r ^ (u - (c'.center (4*j+3) + c'.out (4*j+3) + 1)))
    rw [h.center hj.le, ← h.out _ hj]
    exact hi

theorem plane (F : Trace Label) (A : ℕ → Finset Label) (a R ω : ℝ) :
    (activate F A).plane a R ω c'.short c'.long c'.out c'.N =
      F.plane a R ω c.short c.long c.out c.N := by
  funext u
  rw [Trace.plane, Trace.plane, Damping.Transfer.plane, Damping.Transfer.plane, h.N]
  split
  next hu =>
    unfold Trace.reduced Damping.Transfer.reducedStep
    rw [h.generation hu.le]
    rfl
  · rfl

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
