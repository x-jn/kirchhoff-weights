module

public import Unified.TrialSolve
public import Unified.TrialBase
public import Unified.RestoreFinite
public import Unified.BootstrapTrial

@[expose] public section

/-! # The solution of the physical extension problem -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors
open Cascade.Trial.Active (Periods)
open Bootstrap Weights.Inverse Metric
open Cascade.MarkedFrames (Block)

variable {σ : Type} {p M W K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ η β E f g A T B B₀ L κ C H d : ℝ}
    {b : Values p} {cuts : Cuts p σ}
    {ω δ : Label → ℝ} {ε : ℕ → ℝ} {U : ℕ → ℝ}
    {F G : Periods (S (p := p) (σ := σ))} {P : Reference c.m S (ℝ × ℝ)}
    {X : Parameters c.m (Forecast.State Label)} {Y : c.State}
    {Z : c.SideValues} {E₀ : Energy c.N} {e : ℕ → ℕ}
    {q : Stage.Passive.Constants} {route : HalfStay.Route}

/-- The small pure estimate and the two external lines for the
next induction, now at the physical parameters. -/
structure Accurate (c : Clock σ p (M+1))
    (a R α β μ E d T C κ : ℝ) (U : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ)
    (F G : Periods (S (p := p) (σ := σ))) (P : Reference c.m S (ℝ × ℝ))
    {ω δ : Label → ℝ} (y : c.Shot a R β α μ E d T ω δ) : Prop where
  close : BandsClose c.m F G (c.bandsAt a R β ω δ e K y.r) κ
  fixedEnds : FixedEnds c.m I (c.bandsAt a R β ω δ e K y.r)
  lines : OnLines c.m I F G (c.bandsAt a R β ω δ e K y.r)
    (target c β y.ε y.z P) y.z.1
  pureBound : bound c a R α β U y.ε y.z P C

local notation "box₀" => c.trial a R α μ H q.J E U K Y Z E₀

theorem BoxModel.recover
    (h0 : c.BoxModel a R α β B C U K box₀ X P (closedBall (β,E) η))
    (hi : Improves c a R α β E f g A T B₀ κ (coarse a μ H C q.J L) C b cuts F G U P)
    (hs : PhysicalScale a R α β E A T η W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (u : Stage.Passive.Uniform q a R α μ U c.short c.long K W)
    (hK : 2 ≤ K) (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hF : ∀ k j, Block (F k j)) (hG : ∀ k j, Block (G k j))
    (hroute : Weights.Phase.PreparationRate route μ)
    (hshift : ShiftReady a R α β U c.short c.long)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hP : Regular P I α L (closedBall (β,E) η))
    (hω : ∀ l ∈ support (M+1), 0 < ω l)
    (hfreq : ∀ l ∈ support (M+1), |ω l| ≤ A * Damping.Waits.freq R a l.1)
    (hδ : ∀ l ∈ support (M+1), 0 ≤ δ l ∧ δ l ≤ |ω l| ∧ δ l ≤ U l.1)
    (hε : |ε 0| = 1)
    {t : (box₀).box} {runs : (box₀).box → Restore.Run} {X₀ : (box₀).box → c.State}
    (hsol : c.FixedAt a R β ω δ e K F G box₀ runs X₀ t)
    (hl : c.Launched a R β ω δ ε t.val (runs t)) (ht : c.Stopped a R ω ε (runs t))
    (hmargin : 0 ≤ c.margin β t.val 0)
    (hd : ∀ s < c.N, (runs t).D s ∈ Set.Icc d T)
    (hdef : Defect c a R α β f g B₀ b cuts U ε t.val (runs t))
    (hclose : BandsClose c.m F G (c.bandsAt a R β ω δ e K (runs t)) κ)
    (hfix : FixedEnds c.m I (c.bandsAt a R β ω δ e K (runs t)))
    (hend : SameEnds I (X₀ t) (target c β ε t.val P))
    (htrack : c.TrackedPast q a R α μ U K W route F G
      (c.bandsAt a R β ω δ e K (runs t))
      (c.transfer a R β ω δ (runs t)) (c.exponentAt a R δ (runs t))) :
    ∃ y : c.Shot a R β α μ E d T ω δ,
      y.z = t.val ∧ y.r = runs t ∧ y.ε = ε ∧ c.Accurate a R α β μ E d T C κ U e K F G P y := by
  let y : c.Shot a R β α μ E d T ω δ :=
    shot_of_solves (B := box₀) (Y := runs) (X := X₀)
      (L := fun t => c.bandsAt a R β ω δ e K (runs t)) (t := t)
      hsol hl ht hε hmargin rfl (fun _ _ => rfl) u hK hS hF hG hroute htrack hd
  refine ⟨y,rfl,rfl,rfl,hclose,hfix,?_,?_⟩
  · exact hend.replace hsol.2.2.1
  · exact hi.resolve hs hp u.damping.toReady u.quarter hshift u.positive hH q.hJ hL hC
      hP h0.readings h0.earlier h0.inside hω hfreq hδ hε t runs X₀
      (fun t => c.bandsAt a R β ω δ e K (runs t)) hsol hl ht hmargin
      (fun s hs => (hd s hs).2) hdef hclose hfix hend

end Kirchhoff.Unified.Stage.Restore.Clock
