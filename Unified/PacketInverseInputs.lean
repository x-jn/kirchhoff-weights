module

public import Unified.TrialClosure
public import Unified.InverseEarly
public import Unified.PacketInversePrefix
public import Unified.PacketInverseActive

@[expose] public section

/-!
# Endpoint and passive estimates for the signed packet solver

Both estimates apply to exactly the same box and target family, using
the reference evaluated at the actual packet source parameters.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Damping.Sparse (FrequencyBox runTrace)
open Weights.Coupled (itinerary)
open Weights.Phase (PreparedBands)
open Cascade.UniformInverse (Layout)

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ₀ D₀ μ H T d ξ ρ m l K₀ ψ F₀ B₁ ρ₁ H₂ θ : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U τ : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {route : HalfStay.Route} {e : ℕ → ℕ}
    {model : Parameters c.m (ℝ × ℝ)} {Y : c.State}
    {Z : c.SideValues} {E₀ : Energy c.N}

local notation "box₀" => c.trial a R (μ/4) μ H₀ q.J E U K Y Z E₀
local notation "ref₀" => signedTable c.m b X hf
local notation "F₁" => periodTable β E a f g b y B false
local notation "G₁" => periodTable β E a f g b y B true

open MeasureTheory
open Weights.Cluster (Band Packets)
open Restore.Clock.PacketSystem (PassivePrefix PrefixLines)

variable {D₁ : support (M+1) → Weights.Cluster.Param} {r : support (M+1) → ℝ}
    {ν₁ : ∀ j, Measure (Band (D₁ j) (r j))} [∀ j, IsProbabilityMeasure (ν₁ j)]
    {sys : c.PacketSystem D₁ r ν₁}

local notation "route₀" => itinerary P b
local notation "X₀" => evaluate ref₀ model

theorem TrialData.packet_inputs
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (hb : TrialBudget a μ L ρ₁ C D H₀ Λ H₂ B₁ q.J ν)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (hK : 2 ≤ K)
    (hc : CutAssembly.selectedFamily P B δ₀ D₀ μ b hf)
    (hρ : 0 < ρ₁) (hearly : Early a R μ ρ₁ D H₂ q.J U c.long)
    (hangle : AngleReady a R (μ/4) U c.short c.long K W (q.C*q.F) q.B q.c
      (Weights.Phase.boundaryCost q.B q.c μ (μ/4) (q.C*q.F)) 1)
    (he : ∀ j, e j ≤ W) (hclock : c.out = Weights.Phase.outgoing c.short c.long e)
    (hr : PassiveRoute.Prepared route₀ K) (hrate : Weights.Phase.PreparationRate route₀ μ)
    (hθ : θ ∈ Set.Icc (0:ℝ) κ)
    (hfreq : FrequencyBox a R β A F₀ H ω γ U c.short c.long)
    (hE : L+1 ≤ q.E)
    (hm : Prefix (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long) (p := c.out)
      I a R (μ/4) D U Y ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β,E) (ν/2))
    (hz : ∀ i : c.Slot, ∀ j, ‖Z i j‖ ≤ Damping.Waits.cutoff (μ/4) c.short (c.slotLabel i).1)
    {stop : (box₀).box → ℕ → Packets D₁ r → ℝ}
    (hcentre : ∀ t : (box₀).box, sys.Centre β γ ω t.val (stop t) a R)
    (hband : ∀ t : (box₀).box, PreparedBands route₀ c.short c.long e K (M+1)
      (sys.external a R β γ ω t.val (stop t)) q.B q.c θ μ)
    (ht : ∀ t : (box₀).box, Passive.PacketData q (μ/4) μ c.short c.long e K (M+1)
      (sys.external a R β γ ω t.val (stop t)) (sys.phaseTime t.val (stop t)) route₀)
    (hold : ∀ t : (box₀).box,
      PassivePrefix c q a R (μ/4) μ U e K route₀ F₁ G₁ Y Z
        (sys.phaseTrace β γ ω t.val (stop t)) (sys.external a R β γ ω t.val (stop t)) ∧
      PrefixLines c q a R (μ/4) μ U e K route₀ θ F₁ G₁ Y X₀
        (sys.external a R β γ ω t.val (stop t)))
    (hnew : ∀ (t : (box₀).box) (i : c.Slot), i.future = true → (c.slotLabel i).1+K+3 ≤ M/4 →
      Passive.NewComparison q a R (μ/4) μ U c.short c.long c.out K M (c.slotLabel i).1 c.N
        (sys.external a R β γ ω t.val (stop t) (c.slotLabel i))
        (sys.exponent t.val (stop t) i) (i.model (Z i)))
    (hshift : ∀ t : (box₀).box, ∀ e (i : c.Time e),
      dist (model e i) (sys.sourceParams t.val (stop t) e i) ≤
        weight a R (μ/4) U c.short c.long c.out K M (c.stamp e i) * (energyCap a H₀ μ+1)) :
    (∀ t : (box₀).box, EndComparisons c.m I F₁ G₁ (box₀).α (box₀).w
      (c.bandProducts e K (sys.matrix t.val (stop t))) Y
      (evaluate ref₀ (sys.sourceParams t.val (stop t))) (budget H₂ B₁)) ∧
    (box₀).Caps F₁ G₁ (fun t => c.bandProducts e K (sys.matrix t.val (stop t)))
      (fun t => evaluate ref₀ (sys.sourceParams t.val (stop t)))
      (fun t => sys.transfer t.val (stop t)) (fun t => sys.exponent t.val (stop t)) := by
  have hs : ActiveScale a R (μ/4) μ β ν D q.J H₀ L Λ κₜ ρ₁ H₂ K W U c.short c.long :=
    ⟨h.scales.trial,h.scales.base,hearly.prior,hearly.step,hb.room,hb.positive,hρ,
      hb.one,hb.lipschitz⟩
  obtain ⟨hreg,hext,_,_,_⟩ := h.at_clock htag hp
  obtain ⟨hp',hf'⟩ := c.selected_periods htag hc
  have hy (i : c.Slot) : ‖i.active Y‖ ≤ q.E * i.factor (μ/4) := by
    have hD := h.scales.trial.const.1
    have hL := h.scales.trial.const.2.2.2.1
    have he' : ExternalSize ref₀ I (μ/4) (q.E-1) (closedBall (β,E) ν) :=
      hext.weaken hL (by linarith only [hE]) h.scales.base.gap.le
    have hw := h.scales.base.toSchedule
    refine he'.actual (hm.model hw hD) ?_ ?_ i.time i.external
    · intro k t
      exact (mul_le_mul_of_nonneg_right (hw.err_le _) hD).trans h.scales.base.size
    · exact fun e i => closedBall_subset_closedBall (half_le_self hb.inside.le) (hin e i)
  constructor
  · exact Clock.PacketSystem.packet_ends (stop := stop) hs hp hm hin hreg hext
      hb.nonneg hb.first hb.ends h.scales.uniform hangle he hclock hK hr hrate
      hc.profiles.hyper_left hc.profiles.hyper_right hp' hf' hθ hcentre hband
      (fun t => (hold t).2) hshift
  · exact Clock.PacketSystem.packet_caps (stop := stop) h.scales.uniform hp hfreq
      hclock (by omega) h.scales.short hy hz hc.profiles.hyper_left hc.profiles.hyper_right
      hp' hf' hcentre ht (fun t => (hold t).1) hnew

end Kirchhoff.Unified.Stage
