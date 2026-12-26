module

public import Unified.BootstrapSparse
public import Unified.InverseReference
public import Unified.InverseIdealClock
public import Unified.TrialBase
public import Damping.TransferSteps

@[expose] public section

/-!
# The signed modal sample of every trial point

The guide uses the original cut table on a smaller parameter ball.
All its deviations are read from the trial itself. The absolute
gate center is fixed by the signed nominal orbit.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade Cascade.Factors Cascade.MarkTemplates Weights.CutReference
open Restore Metric Damping.Sparse Damping.Transfer.Modal

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g R α μ β E δ D ν κ C L V J H B₁ : ℝ} {U τ : ℕ → ℝ}
    {V₀ : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {T₀ : Key → ℝ} {n : MovingMarks β E B V₀ y T₀}
    {P : CutAssembly.System a f g β E y T₀} {Z : Four n P} {b : Values p}
    {X : Parameters c.m (Forecast.State Label)} {Y : c.State} {Z₀ : c.SideValues}
    {E₀ : Energy c.N} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {A F G T m d I N ε r : ℝ}

theorem TrialScale.sample_trial
    (h : TrialScale a R α μ β ν C J H L V κ K W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hframe : ∀ r, (P r).b.frame = CutFrame.frame r)
    (hc : Calibrated Z δ D G T I)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hν : ν ≤ r) (hr₀ : r ≤ δ) (hd : I * r ≤ d/4)
    (hκ : Tiny G T I (G⁻¹*δ/2) δ d κ)
    (ho : ∀ l, |ω l - R * Ω a f g b l| ≤ I) (hN : N⁻¹ ≤ δ)
    (hτ : c.Centers P b hframe τ)
    (hx : c.BoxModel a R α β B₁ C U K (c.trial a R α μ H J E U K Y Z₀ E₀) X (signedTable c.m b Z hframe) (closedBall (β,E) ν))
    (hin : ∀ e i, Clock.forecast (c := c) β X e i ∈ closedBall (β,E) (ν/2))
    (hdrift : EdgeDrift (Clock.forecast (c := c) β X)
      (pureWeight c.m a R U c.short c.long c.out) V)
    (hr : Regular (signedTable c.m b Z hframe) EdgeTypes.I α L (closedBall (β,E) ν))
    (he : ExternalSize (signedTable c.m b Z hframe) EdgeTypes.I μ L (closedBall (β,E) ν))
    (hf : FrequencyBox a R β A F G ω γ U c.short c.long)
    (h₄ : FourthBound a R α ε c.short)
    (hε : ε ∈ Set.Icc 0 1) (hsmall : G*ε ≤ 1)
    (hmargin : Damping.Arcs.boost G T * (Damping.Arcs.ceiling G * ε) ≤ 1)
    {runs : (c.trial a R α μ H J E U K Y Z₀ E₀).box → Restore.Run}
    (hpass : c.Passage a R β ω (fun i => Real.sqrt β * γ (ω i))
      1 (fun _ => T) τ (fun _ => d) (fun _ => m) (fun t : (c.trial a R α μ H J E U K Y Z₀ E₀).box => t.val) runs)
    (hE : ∀ j, (c.trial a R α μ H J E U K Y Z₀ E₀).E₀ j + (c.trial a R α μ H J E U K Y Z₀ E₀).energyRad j ≤ G)
    (hm : ∀ t : (c.trial a R α μ H J E U K Y Z₀ E₀).box, ∀ s ≤ c.N, δ^2/2 ≤ c.margin β t.val s) :
    ∀ t : (c.trial a R α μ H J E U K Y Z₀ E₀).box, ∃ s : Sample c Z b (closedBall (β,E) r), s.z = t.val ∧
      Trial (runTrace c β ω γ (runs t)) (s.model δ) a R A F G T (G⁻¹*δ/2) I N ε κ
        U c.short c.long c.out c.N := by
  intro t
  have hp₀ (j : ℕ) (hj : j ≤ c.N) : 0 ≤ c.margin β t.val j :=
    (div_nonneg (sq_nonneg δ) zero_le_two).trans (hm t j hj)
  have hs (j : ℕ) (_ : j ≤ c.N) : |(1 : ℕ → ℝ) j| = 1 := abs_one
  obtain ⟨hq,_,ht⟩ := h.all (t := t) hp hx.readings hx.earlier hin hdrift hr he hs hp₀
  let s : Sample c Z b (closedBall (β,E) r) :=
    ⟨hframe,t.val,c.matches_box hx.start.anchored t,mem_closedBall_self (h.room.1.le.trans hν),
      fun e i => closedBall_subset_closedBall hν (hq e i)⟩
  have hv := valid_of_passage (box := (c.trial a R α μ H J E U K Y Z₀ E₀)) hpass hf h₄ hx.start.anchored
    (fun _ _ => rfl) (fun _ hj => hs _ hj.le) hE hε hsmall hmargin t (fun _ hj => hp₀ _ hj.le)
  have hsub : closedBall (β,E) r ⊆ closedBall (β,E) δ := closedBall_subset_closedBall hr₀
  have hg := s.steps hc hz hsub
    (fun _ hq => (mul_le_mul_of_nonneg_left (mem_closedBall.mp hq) (zero_le_one.trans hc.one)).trans hd)
    hκ ho (fun _ hj => hm t _ hj.le) ht (hpass.launch t) hv
    (timer_eq c hframe hc.room h.ready.apos hz hτ) (hpass.hit t)
  refine ⟨s,rfl,trial_of_steps hv hg (fun j _ => s.floor hc hz hsub hN j) ?_⟩
  exact (tame_of_steps (Y := t.val.1) (Y₀ := s.refState)
    (hpass.launch t) hg h.ready.toSchedule s.deviations s.terminal).trans ht

end Kirchhoff.Unified.Stage.Bootstrap
