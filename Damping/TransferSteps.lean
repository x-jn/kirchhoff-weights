module

public import Damping.TransferLaunch
public import Damping.TransferTimer
public import Damping.TransferBudget
public import Damping.TransferArrival
public import Unified.RestorePassage

@[expose] public section

/-!
# The old-mode guide on the physical passage

Every object in the statement is defined before making any old-mode
estimate. In particular, the two parameter readings and the deviation
sum come from the input point of the finite trial.
-/

noncomputable section
namespace Damping.Transfer.Modal.Sample

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (tameSum pureWeight)
open Damping.Arcs Damping.Sparse Damping.Waits Metric

variable {p M : ℕ} [NeZero p] {a f g β E R C J D δ T d η ν κ ε A L : ℝ}
    {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {N : Key → ℝ} {m : MovingMarks β E B V y N}
    {P : CutAssembly.System a f g β E y N} {Z : Four m P} {b : Values p}
    {Q : Set (ℝ × ℝ)} {cl : Clock Bool p M}
    {ω : Kirchhoff.Cascade.Label → ℝ} {γ : ℝ → ℝ} {U τ : ℕ → ℝ} {Y : Run}

variable (s : Sample cl Z b Q)

theorem within (hc : Calibrated Z δ D C T J)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hq : Q ⊆ closedBall (β,E) δ)
    (hd : ∀ q ∈ Q, J * dist q (β,E) ≤ d/4) (u : ℕ) :
    |(s.rows u).time (s.q u) - timer cl Z s.frame b u| ≤ d/4 :=
  (timer_lip cl s.frame hc hz u (hq (s.q u).property)).trans (hd _ (s.q u).property)


theorem floor (hc : Calibrated Z δ D C T J)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hq : Q ⊆ closedBall (β,E) δ)
    (hη : η⁻¹ ≤ δ) (u : ℕ) :
    η⁻¹ ≤ (s.model δ).center u - (s.model δ).width u :=
  hη.trans ((s.regular hc.room hc.margin hq hz u).floor (s.q u))

theorem error_at (hs : Schedule a R U cl.short cl.long)
    (ht : 2 * tameSum (pureWeight cl.m a R U cl.short cl.long cl.out)
      (cl.parameters β 1 s.z) s.z.1 s.refState ≤ κ)
    (u : ℕ) (hu : u < cl.N) :
    s.x u + radius a R U cl.short cl.long cl.out u ≤ κ := by
  obtain ⟨e,i,k,rfl,hk⟩ := cl.locate hu
  rw [s.x_at e hk]
  exact term_le hs ht e i


theorem steps (hc : Calibrated Z δ D C T J)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hq : Q ⊆ closedBall (β,E) δ)
    (hd : ∀ q ∈ Q, J * dist q (β,E) ≤ d/4)
    (hk : Tiny C T J (C⁻¹*δ/2) δ d κ)
    (ho : ∀ l, |ω l - R * Ω a f g b l| ≤ J)
    (hm : ∀ u < cl.N, δ^2/2 ≤ cl.margin β s.z u)
    (ht : 2 * tameSum (pureWeight cl.m a R U cl.short cl.long cl.out)
      (cl.parameters β 1 s.z) s.z.1 s.refState ≤ κ)
    (hl : cl.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) 1 s.z Y)
    (hv : (runTrace cl β ω γ Y).Valid a R A L C T ε U cl.short cl.long cl.out cl.N)
    (hτ : ∀ u < cl.N, τ u = timer cl Z s.frame b u)
    (hstop : ∀ u < cl.N, Hit T (τ u) d 1 ν
      (ω (cl.omitted (u+1)) / cl.unit a R u)
      (Y.x u (cl.omitted (u+1))) (Y.v u (cl.omitted (u+1))) (Y.D u)) :
    ∀ u < cl.N, (s.model δ).AtStep (runTrace cl β ω γ Y) a R C J T
      (C⁻¹*δ/2) U cl.short cl.long cl.out cl.N u := by
  intro u hu
  obtain ⟨e,i,k,rfl,hi⟩ := cl.locate hu
  have hs := (hv.box _ hu).schedule
  have he := s.entry hl hs (zero_le_one.trans hc.one) ho e hi
  have hr := s.regular hc.room hc.margin hq hz (cl.stamp e i)
  refine he.step hr hv hu ?_ (s.exit hl hs.apos (fun _ hz => hc.speed (hm _ hz)) e hi) ?_

  · rw [s.v_at e hi]
    exact norm_nonneg _
  · refine he.recorded hr hv hu hc.error hk (s.error_at hs ht _ hu)
      (s.within hc hz hq hd _) (ν := ν) ?_
    have hh := hstop _ hu
    rw [hτ _ hu] at hh
    dsimp only
    rw [rows,calendar_receiver cl Z s.frame b hu]
    exact hh

end Damping.Transfer.Modal.Sample

