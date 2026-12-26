module

public import Damping.SparseFamily
public import Damping.SparseScope
public import Unified.BootstrapSample

@[expose] public section

/-!
# Physical trial data at every point of the active box

The input state, passive centers and energy centers are arbitrary.
For the extension step they are given by the spliced forecast. The
same parameter point determines the old comparison, the true plane,
the left and right band products and the readings used for recovery.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.EdgeTypes Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four)
open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Inverse (BandsClose FixedEnds Energy)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap
open Damping.Transfer.Modal (Calibrated Tiny)
open Metric

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ R A L C T J N Y₁ μ ν D Λ κₜ H₀ B₀ κ G d : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {b : Values p} {frame : ∀ j, (P j).b.frame = CutFrame.frame j}
    {q : Passive.Constants} {U : ℕ → ℝ}
    {e : ℕ → ℕ} {F θ ε r m τ lo hi B₁ : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ} {t₀ : ℕ → ℝ}
    {P₀ : Kirchhoff.Weights.Old.Reference (closedBall (β,E) r)}
    {x : Parameters c.m (Kirchhoff.Unified.Forecast.State Label)}
    {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N}

local notation "box₀" => c.trial a R (μ/4) μ H₀ q.J E U K Y Z E₀

theorem readings_of_system
    (hdata : TrialData X b frame R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (hsel : CutAssembly.selectedFamily P B lo hi μ b frame) (htag : c.tag = tags (signs P))
    (hguide : Guidance X b P₀ δ L Y₁ μ K) (hcal : Calibrated X δ L G T J)
    (hc : Transfer.Constants G T (G⁻¹*δ/2) J Y₁ N) (hN : N⁻¹ ≤ δ)
    (hb : Transfer.Budget a R (μ/4) (max A F) G T (G⁻¹*δ/2) J Y₁ N (Real.exp (-δ)) κₜ
      U c.short c.long W)
    (hk : Transfer.Width a F⁻¹ (max A F) N (Real.exp (-δ)) θ (μ/4) K)
    (hA : Transfer.pastConst (2*N) a F⁻¹ ≤ q.A) (hT : T ≤ q.d)
    (hθ : θ < 1) (hS : ∀ j, c.short (j+1) ≤ a^θ * c.short j)
    (hν : ν ≤ r) (hr : r ≤ δ) (hd : J * r ≤ d/4)
    (htiny : Tiny G T J (G⁻¹*δ/2) δ d κₜ)
    (ho : ∀ l, |ω l - R * Ω a f g b l| ≤ J)
    (hf : FrequencyBox a R β A F G ω γ U c.short c.long)
    (h₄ : FourthBound a R (μ/4) ε c.short)
    (hε : ε ∈ Set.Icc 0 1) (hsmall : G*ε ≤ 1)
    (hmargin : Arcs.boost G T * (Arcs.ceiling G * ε) ≤ 1)
    (hp : Allowed c.short c.long W c.out) (he : outgoing c.short c.long e = c.out)
    (h0 : c.BoxModel a R (μ/4) β B₁ D U K box₀ x (signedTable c.m b X frame)
      (closedBall (β,E) ν))
    (hin : ∀ i j, Clock.forecast (c := c) β x i j ∈ closedBall (β,E) (ν/2))
    (hdrift : EdgeDrift (Clock.forecast (c := c) β x)
      (pureWeight c.m a R U c.short c.long c.out) Λ)
    (hcenter : c.Centers P b frame t₀)
    {runs : (box₀).box → Run}
    (hpass : c.Passage a R β ω (fun i => Real.sqrt β * γ (ω i))
      1 (fun _ => T) t₀ (fun _ => d) (fun _ => m) (fun t : (box₀).box => t.val) runs)
    (hE : ∀ j, (box₀).E₀ j + (box₀).energyRad j ≤ G)
    (hm : ∀ t : (box₀).box, ∀ s ≤ c.N, δ^2/2 ≤ c.margin β t.val s)
    (hbands : ∀ t, PreparedBands (itinerary P b) c.short c.long e K (M+1)
      (c.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) (runs t)) q.B q.c τ μ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) κ) :
    let route := itinerary P b
    let P₁ := periodTable β E a f g b v B false
    let P₂ := periodTable β E a f g b v B true
    let Δ := fun i => Real.sqrt β * γ (ω i)
    ∃ w : ∀ t, Passive.PreparedTrial q a R (μ/4) μ U c.short c.long e K W (M+1)
        (runTrace c β ω γ (runs t)) (c.reduced a R β ω Δ (runs t)) route,
      ∀ t,
        let Aₜ := c.bandsAt a R β ω Δ e K (runs t)
        (w t).M = N ∧ (w t).T = T ∧ (w t).t = τ ∧ (w t).B = max A F ∧
        c.TrackedPast q a R (μ/4) μ U K W route P₁ P₂ Aₜ (c.transfer a R β ω Δ (runs t))
          (c.exponentAt a R Δ (runs t)) ∧
        (∀ j < c.N, (runs t).D j ∈ Set.Icc N⁻¹ T) ∧
        BandsClose c.m P₁ P₂ Aₜ κ ∧ FixedEnds c.m I Aₜ ∧
        ∀ l : c.Slot, c.Reading e K (c.reduced a R β ω Δ (runs t)) route l
          (l.product Aₜ) (l.vector P₁ P₂) := by
  obtain ⟨hreg,hext⟩ := regular_of_system hdata htag hp
  have ht := hdata.scales.trial.sample_trial (c := c) (X := x) (Y := Y) (Z₀ := Z) (E₀ := E₀)
    hp frame hcal hguide.factors hν hr hd htiny ho hN hcenter h0 hin hdrift hreg hext
    hf h₄ hε hsmall hmargin hpass hE hm
  exact readings_of_family hguide hsel htag hpass ht hf hdata.scales.uniform hc hp he hb hk
    hA hT hθ hS hbands hτ

end Damping.Sparse
