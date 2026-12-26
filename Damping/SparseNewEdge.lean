module

public import Damping.SparseConnection
public import Damping.SparseScope
public import Unified.BootstrapSample

@[expose] public section

/-!
# All periods of the last edge in the comparison box

There is one estimate on all source readings. The coefficient in the
estimate is fixed before choosing the tube width and stage.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.EdgeTypes Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four)
open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Weights.Old (Period)
open Kirchhoff.Unified.Select (actualQuad connectionPeriod)
open Kirchhoff.Gevrey.Averaging (Admissible)
open Damping.Arcs (Control stiffness ceiling)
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
    {x : Parameters c.m (Kirchhoff.Unified.Forecast.State Label)}
    {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N}

local notation "box₀" => c.trial a R (μ/4) μ H₀ q.J E U K Y Z E₀


theorem last_of_system
    (hdata : TrialData X b frame R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (htag : c.tag = tags (signs P)) (hcal : Calibrated X δ L G T J)
    (hc : Transfer.Constants G T (G⁻¹*δ/2) J Y₁ N) (hN : N⁻¹ ≤ δ)
    (hcap : VisitCap X δ N) (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hfp : 0 < f) (hfg : f < g) (hquad : actualQuad a f g ω R M ∈ closedBall 1 δ)
    (hν : ν ≤ r) (hr : r ≤ δ) (hd : J * r ≤ d/4)
    (htiny : Tiny G T J (G⁻¹*δ/2) δ d κₜ)
    (ho : ∀ l, |ω l - R * Ω a f g b l| ≤ J)
    (hf : FrequencyBox a R β A F G ω γ U c.short c.long)
    (h₄ : FourthBound a R (μ/4) ε c.short)
    (hε : ε ∈ Set.Icc 0 1) (hsmall : G*ε ≤ 1)
    (hmargin : Arcs.boost G T * (Arcs.ceiling G * ε) ≤ 1)
    (hp : Allowed c.short c.long W c.out)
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
    (hm : ∀ t : (box₀).box, ∀ s ≤ c.N, δ^2/2 ≤ c.margin β t.val s) :
    ∀ t, ∀ i k : c.Time (Fin.last M), k.val = i.val+1 →
      let j := c.stamp (Fin.last M) i
      let u := Clock.forecast (c := c) β x (Fin.last M) i
      let p₀ := connectionPeriod X ω R M u i.val
      let cost := periodCost J Y₁ (coarse a μ H₀ D q.J L) (energyCap a H₀ μ + 1)
      Control (ceiling G) ((runs t).T j) (stiffness (support (M+1)) β ((runs t).x j)) ∧
      Admissible N ((runs t).D j) ∧ Period.Valid N p₀ ∧
      Period.Close p₀ (Transfer.physical (stiffness (support (M+1)) β ((runs t).x j))
        ((runs t).D j)) (cost * c.trialWeight a R (μ/4) U K j) := by
  obtain ⟨hreg,hext⟩ := regular_of_system hdata htag hp
  have ht := hdata.scales.trial.sample_trial (c := c) (X := x) (Y := Y) (Z₀ := Z) (E₀ := E₀)
    hp frame hcal hz hν hr hd htiny ho hN hcenter h0 hin hdrift hreg hext
    hf h₄ hε hsmall hmargin hpass hE hm
  intro t i k hi
  obtain ⟨s,hsz,hs⟩ := ht t
  have h := hdata.scales.trial
  have hpos (j : ℕ) (hj : j ≤ c.N) : 0 ≤ c.margin β t.val j :=
    (div_nonneg (sq_nonneg δ) zero_le_two).trans (hm t j hj)
  have hD := h.const.1.trans (coarse_ge h.ready.apos (h.ready.alpha.trans h.calm.1.gap)
    h.const.2.2.1 h.const.2.1 h.const.2.2.2.1 D)
  obtain ⟨_,hb,_⟩ := h.all (t := t) (ε := 1) hp h0.readings h0.earlier hin hdrift
    hreg hext (fun _ _ => abs_one) hpos
  have hshift := h0.readings.shift (t := t) (ε := 1) h.ready h.quarter h.shift
    (c.matches_box c.trial_anchored t) (fun _ _ => rfl) (fun _ _ => rfl)
    (C := energyCap a H₀ μ) (fun _ => le_rfl) (Fin.last M) i abs_one
    (hpos _ (c.stamp_le _ _))
  refine connection_at_last hs hc hcal hcap (closedBall_subset_closedBall hr) hz
    h.ready.toSchedule hfp hfg ho hquad hD h.ready.alpha.le ?_ (hpass.time t) hi
    (closedBall_subset_closedBall ((half_le_self h.room.1.le).trans (hν.trans hr)) (hin _ _)) ?_
  · rw [hsz]
    exact hb
  · rw [hsz]
    exact hshift

end Damping.Sparse

