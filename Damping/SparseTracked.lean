module

public import Damping.SparseRecovered
public import Unified.RestorePast

@[expose] public section

/-!
# Tracking a solved path with the same constants as the passive box

The excess return count and all expanding roots are given explicitly.
In particular the tracked model has no choice of a new divisor or of
a different speed at which to accumulate damping.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Cascade.MarkedFrames (Block)
open Kirchhoff.Weights.Phase Kirchhoff.Weights.Inverse
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive
open Kirchhoff.Unified.Stage.Restore
open Real

variable {σ : Type} {p M K W : ℕ} [NeZero p] {cl : Clock σ p M}
    {left right : Periods (S (p := p) (σ := σ))}
    {T : Bands cl.m S} {Y : Run} {q : Constants} {V : ℕ → ℝ}
    {β R a A₀ α μ η θ ε : ℝ} {ω g : Label → ℝ} {r : HalfStay.Route}

/-- The tracked path used by the direct initial-value estimate, at the
identical physical parameters and time indices. -/
theorem ObservedRun.tracked
    (ho : ObservedRun cl a R β ω g Y left T r K A₀ q.A q.d μ η ε)
    (u : Uniform q a R α μ V cl.short cl.long K W)
    (hp : Allowed cl.short cl.long W cl.out)
    (hβ : β ≤ 1) (hg : ∀ i ∈ support M, 0 ≤ g i ∧ 1 + g i ≤ V i.1)
    (hl : ∀ k j, Block (left k j)) (hr : ∀ k j, Block (right k j))
    (hK : 2 ≤ K) (hprep : Prepared r K) (hrate : PreparationRate r μ)
    (ht : LineTest r K A₀ η q.B q.c θ ε) :
    cl.TrackedPast q a R α μ V K W r left right T
      (cl.transfer a R β ω (fun i => Real.sqrt β * g i) Y)
      (cl.exponentAt a R (fun i => Real.sqrt β * g i) Y) := by
  intro z hz hne
  have hm := cl.slotLabel_mem z
  have hi : 1 ≤ (cl.slotLabel z).1 := by rw [(cl.slotLabel_intro z hz).1]; omega
  have hclock := u.clock hp hβ (hg _ hm).1 (hg _ hm).2
  have hv := z.vector_unit hl hr
  have hin := past_slot_inner cl (right := right) z hz hK hprep hl (ho.period z hz)
  have hend : pastStop cl.short cl.long (excess cl.short cl.long cl.out) (cl.slotLabel z) =
      z.inner := by rw [pastStop_eq hp,cl.past_inner z hz]
  have hd (j : ℕ) (hj : j < pastStop cl.short cl.long (excess cl.short cl.long cl.out)
      (cl.slotLabel z)) : Y.D j ≤ q.d := by
    rw [pastStop_eq hp] at hj
    exact ho.duration j (hj.trans (cl.strict (mem_support.mp hm)))
  have hb := ht _ _ _ _ _ _ ho.returns ho.passed (cl.slotLabel z)
  have ht' := (past_of_observations hK hrate u.positive.le ho.returns hb hi hne
    (mem_support.mp hm).le hv hin hd (ho.far z hz hne)).2.1
  have htr := ho.returns.past hrate u.positive.le (mem_support.mp hm).le
  rw [hend] at ht' htr
  refine ⟨excess cl.short cl.long cl.out,Y.D,_,β,g (cl.slotLabel z),
    funext (fun m => Nat.add_sub_of_le (hp m).1),hclock,cl.exponent_eq a R β g Y z,
    ho.product z hz,?_,fun _ => divisors_one ..,htr⟩
  rw [u.decay]
  exact ht'

end Damping.Sparse
