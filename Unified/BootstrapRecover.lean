module

public import Unified.BootstrapDefect
public import Unified.TrialRecover
public import Unified.TrialSystem
public import Damping.SparseDynamics

@[expose] public section

/-!
# Recovery in the signed physical system

The old-stage equality, common duration interval and improved bound
are recovered from one fixed point. The input clock can be any clock
with the prescribed signed tags.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Damping.Sparse (FrequencyBox)
open Damping.Waits (middle middle_succ edgeSteps)

/-- The recovered shot supplies the full dynamical input needed
when it is reused as the prefix of the following stage. -/
theorem Restore.Clock.Shot.dynamics {σ : Type} {p M : ℕ} [NeZero p]
    {c : Clock σ p M} {a R β α μ E l T A F H : ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ}
    (z : c.Shot a R β α μ E l T ω (dragOf β ω γ))
    (hf : FrequencyBox a R β A F H ω γ U c.short c.long) :
    Dynamics c a R α β E A T U ω (dragOf β ω γ) z.ε z.z z.r := by
  obtain ⟨hω,hfreq,hδ⟩ := hf.spectra M
  exact ⟨z.equations,z.launch,z.stop,z.small,hω,z.orientation,z.root,z.first,
    fun _ hs => (z.duration _ hs).2,hfreq,hδ⟩

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ₀ D₀ μ H T d ξ ρ m l K₀ ψ F₀ B₁ : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U τ : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {route : HalfStay.Route} {e : ℕ → ℕ}
    {X₁ : Parameters c.m (Forecast.State Label)} {Y : c.State}
    {Z : c.SideValues} {E₀ : Energy c.N}

local notation "box₀" => c.trial a R (μ/4) μ H₀ q.J E U K Y Z E₀
local notation "ref₀" => signedTable c.m b X hf
local notation "F₁" => periodTable β E a f g b y B false
local notation "G₁" => periodTable β E a f g b y B true
local notation "δ₁" => dragOf β ω γ

theorem TrialData.recover
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (hK : 2 ≤ K) (hroute : Weights.Phase.PreparationRate route μ)
    (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ b hf)
    (hδ : 0 < δ₀) (hd : d ≤ δ₀) (hsrc : Clock.Sources P b hf ρ) (hτ : c.Centers P b hf τ)
    (hu : Arc.Uniform β E H T m ξ d l K₀ B₀ ψ)
    (hψ : (β+3)*ψ ≤ ρ) (hfreq : FrequencyBox a R β A F₀ H ω γ U c.short c.long)
    (hmodel : c.BoxModel a R (μ/4) β B₁ D U K box₀ X₁ ref₀ (closedBall (β,E) ν))
    (hx : c.BoxInputs a R (μ/4) β E m H T d ξ l ψ ω δ₁ (localFreq a f g b) U 1 τ
      box₀ (fun e i => signedPath P b hf (c.m.kind e) i.val))
    {t : (box₀).box} {runs : (box₀).box → Run} {X₀ : (box₀).box → c.State}
    (hy : c.Paired a R β H E ω δ₁ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => ξ) (fun t : (box₀).box => t.val) runs)
    (hsol : c.FixedAt a R β ω δ₁ e K F₁ G₁ box₀ runs X₀ t)
    (hclose : BandsClose c.m F₁ G₁ (c.bandsAt a R β ω δ₁ e K (runs t)) κ)
    (hfix : FixedEnds c.m I (c.bandsAt a R β ω δ₁ e K (runs t)))
    (hend : SameEnds I (X₀ t) (target c β 1 t.val ref₀))
    (htrack : c.TrackedPast q a R (μ/4) μ U K W route F₁ G₁
      (c.bandsAt a R β ω δ₁ e K (runs t))
      (c.transfer a R β ω δ₁ (runs t)) (c.exponentAt a R δ₁ (runs t))) :
    ∃ z : c.Shot a R β (μ/4) μ E l T ω δ₁, z.z = t.val ∧ z.r = runs t ∧ z.ε = 1 ∧
      c.Accurate a R (μ/4) β μ E l T D κ U e K F₁ G₁ ref₀ z := by
  have hs := h.scales
  obtain ⟨hD,_,hH,hL,_⟩ := hs.trial.const
  obtain ⟨hω,hmax,hdrag⟩ := hfreq.spectra (M+1)
  have hdef := hy.defect hs.base.apos hc hδ hd hsrc hτ hu hx hψ hmodel.start.anchored t
  have hN : 0 < c.N := by
    change 0 < middle c.short c.long c.out (M+1)
    rw [middle_succ,edgeSteps]
    omega
  have hdur (s : ℕ) (h₀ : s < c.N) : (runs t).D s ∈ Set.Icc l T := by
    obtain ⟨e,i,j,rfl,hj⟩ := c.locate h₀
    obtain ⟨_,_,hp'⟩ := hx.inputs e i j hj
    have hhit := hy.hit t _ h₀
    exact ⟨(hp' t).1.lower.trans hhit.arrival.1.le,hhit.mem.2⟩
  cases c with
  | mk tag S H' u =>
    change tag = _ at htag
    subst tag
    obtain ⟨hreg,_,_,_,him⟩ := h.stages u hp M
    exact hmodel.recover him hs.physical hp hs.uniform hK hs.short
      hc.profiles.hyper_left hc.profiles.hyper_right hroute hs.shift hH hL hD hreg
      hω hmax hdrag abs_one hsol (hy.launch t) (hy.stop t) (hy.margin t 0 hN).le hdur
      hdef hclose hfix hend htrack

end Kirchhoff.Unified.Stage
