module

public import Unified.PacketArcShots
public import Unified.TrialClosure
public import Unified.InverseEarly

@[expose] public section

/-!
# Signed packet rows on a single trial box

The model is the prescribed parameter path. Its displacement from the
actual packet reading is charged once, in the linearized estimate.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E μ T B₁ ρ₁ H₂ : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {U : ℕ → ℝ}
    {q : Passive.Constants} 
    {model : Parameters c.m (ℝ × ℝ)} {Y : c.State}
    {Z : c.SideValues} {E₀ : Energy c.N}

local notation "box₀" => c.trial a R (μ/4) μ H₀ q.J E U K Y Z E₀
local notation "ref₀" => signedTable c.m b X hf

open MeasureTheory
open Weights.Cluster (Band Packets)
variable {η : ℝ}

variable {D₁ : support (M+1) → Weights.Cluster.Param} {r : support (M+1) → ℝ}
    {ν₁ : ∀ j, Measure (Band (D₁ j) (r j))} [∀ j, IsProbabilityMeasure (ν₁ j)]
    {sys : c.PacketSystem D₁ r ν₁}


theorem TrialData.packet_shots
    (h : TrialData X b hf R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (hb : TrialBudget a μ L ρ₁ C D H₀ Λ H₂ B₁ q.J ν)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out)
    (hρ : 0 < ρ₁) (hearly : Early a R μ ρ₁ D H₂ q.J U c.long)
    (hdom : Domains a β E f g b (signedCut P) (signedPath P b hf) ρ₁ H₂)
    (hroom : Room X η L) (hν : ν ≤ η)
    (hprofile : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (hm : Prefix (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long) (p := c.out)
      I a R (μ/4) D U Y ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β,E) (ν/2))
    (hd : EdgeDrift model (pureWeight c.m a R U c.short c.long c.out) Λ)
    {stop : (box₀).box → ℕ → Packets D₁ r → ℝ}
    (hshift : ∀ t : (box₀).box, ∀ e (i : c.Time e),
      dist (model e i) (sys.sourceParams t.val (stop t) e i) ≤
        weight a R (μ/4) U c.short c.long c.out K M (c.stamp e i) * (energyCap a H₀ μ+1))
    (hold : ∀ t : (box₀).box, OldComparisons a f g b (signedCut P) (fun _ _ => (β,E))
      Y t.val.1 (c.report (sys.response t.val (stop t))) (box₀).w (μ/4) B₁ (reserve ρ₁ H₂ q.J))
    (hnew : ∀ t : (box₀).box, NewComparisons a f g b (signedCut P)
      (sys.sourceParams t.val (stop t)) t.val.1
      (c.report (sys.response t.val (stop t))) (box₀).w (μ/4) B₁) :
    ∀ t : (box₀).box, Shots c.m I (EdgeTypes.derivatives P b hf) (box₀).α (box₀).w
      Y t.val.1 (c.report (sys.response t.val (stop t))) H₂ B₁ (threshold H₂ q.J) := by
  have hs : ActiveScale a R (μ/4) μ β ν D q.J H₀ L Λ κₜ ρ₁ H₂ K W U c.short c.long :=
    ⟨h.scales.trial,h.scales.base,hearly.prior,hearly.step,hb.room,hb.positive,hρ,
      hb.one,hb.lipschitz⟩
  obtain ⟨hr,he,_,_,_⟩ := h.at_clock htag hp
  have ha := hs.tail.apos
  intro t
  exact hs.packet_shots (sys := sys) hm hin hd hr he hdom (signed_nominal hroom ha hf hprofile c.m)
    (fun e i j hj q hq => signed_orbit hroom ha hf hprofile c.m e i j hj q
      (closedBall_subset_closedBall hν hq)) hb.parameter hb.drift t (stop t)
    (hshift t) (hold t) (hnew t)

end Kirchhoff.Unified.Stage
