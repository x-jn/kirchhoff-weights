module

public import Weights.PhaseShotsInput
public import Weights.PhaseShotsBounds
public import Unified.ForecastCollected

@[expose] public section

/-!
# The next forecast from the signed fixed point

The same trial supplies the inverse future products in the matching
equation and the physical coefficient arrays. The frequency box used
at selection gives the cost bound via the physical scale.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.History

open Cascade Cascade.Directions Unified Unified.Stage
open Cascade.MarkedFrames (Block)
open Cascade.EdgeTypes (I)
open Damping.Sparse (runTrace)
open Bootstrap (Reference ExternalSize pureWeight evaluate PhysicalScale costFactor)
open Forecast (Parameter)

variable {σ : Type} {p : ℕ} [NeZero p]
    {a R β α μ E d T : ℝ} {γ : ℝ → ℝ} {idx : Modes}
    {V S H : ℕ → ℝ} {M K : ℕ} {q : Passive.Constants}
    {e : ℕ → ℕ} {tag : ℕ → σ}
    {P Q : Trial.Active.Periods (EdgeTypes.S (p := p) (σ := σ))}
    {r : HalfStay.Route} {η A B F C D L : ℝ}

local notation "Hist" => History σ p a R β α μ E d T γ S H idx
local notation "clk" => clockAt p (M+1) S H e tag

theorem Adequate.of_trial {Z : (clk).State}
    {Y : Reference (clk).m EdgeTypes.S Parameter} {Ω : Set Parameter}
    (y : OrbitShot p a R β α μ E d T γ S H idx (M+1) e tag)
    (u : Passive.PreparedTrial q a R α μ V S H e K (width K) (M+1)
      (runTrace clk β (carrier idx) γ y.r)
      ((clk).reduced a R β (carrier idx) (drag β γ idx) y.r) r)
    (hline : Inverse.OnLines (clk).m I P Q
      ((clk).bandProducts e K ((clk).reduced a R β (carrier idx) (drag β γ idx) y.r)) Z y.z.1)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hp : ∀ b : (clk).Slot, b.future = false →
      r.U ((clk).slotLabel b) (introEdge ((clk).slotLabel b)) =
        ofPairOp (P ((clk).m.kind b.edge) b.pair))
    (hf : ∀ b : (clk).Slot, b.future = true →
      r.U ((clk).slotLabel b) (removeEdge ((clk).slotLabel b)+1) =
        ofPairOp (Q ((clk).m.kind b.edge) b.pair))
    (hs : Bootstrap.Scale a R α μ L 1 D V S H) (hD : 0 ≤ D)
    (hy : Inverse.NodeBound (clk).m I α (pureWeight (clk).m a R V S H (outgoing S H e))
      (y.z.1 - evaluate Y ((clk).parameters β y.ε y.z)) D)
    (hq : ∀ d i, (clk).parameters β y.ε y.z d i ∈ Ω)
    (he : ExternalSize Y I α (q.E-1) Ω)
    (hc : (clk).Controls a R β A V (carrier idx) (drag β γ idx) y.r) :
    Adequate q (4 * Damping.Arcs.ceiling A * T) V K (.solved e tag y : Hist (M+1)) := by
  apply Adequate.of_input (W := width K)
  exact Forecast.shot_input (γ := γ) (ω := carrier idx) y u rfl hline hl hr hp hf hs hD
    hy hq he hc

theorem Adequate.of_controlled {Z : (clk).State}
    {Y : Reference (clk).m EdgeTypes.S Parameter}
    (y : OrbitShot p a R β α μ E d T γ S H idx (M+1) e tag)
    (u : Passive.PreparedTrial q a R α μ V S H e K (width K) (M+1)
      (runTrace clk β (carrier idx) γ y.r)
      ((clk).reduced a R β (carrier idx) (drag β γ idx) y.r) r)
    (hline : Inverse.OnLines (clk).m I P Q
      ((clk).bandProducts e K ((clk).reduced a R β (carrier idx) (drag β γ idx) y.r)) Z y.z.1)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hp : ∀ b : (clk).Slot, b.future = false →
      r.U ((clk).slotLabel b) (introEdge ((clk).slotLabel b)) =
        ofPairOp (P ((clk).m.kind b.edge) b.pair))
    (hf : ∀ b : (clk).Slot, b.future = true →
      r.U ((clk).slotLabel b) (removeEdge ((clk).slotLabel b)+1) =
        ofPairOp (Q ((clk).m.kind b.edge) b.pair))
    (hs : Bootstrap.Scale a R α μ L 1 D V S H) (hD : 0 ≤ D)
    (hy : Inverse.NodeBound (clk).m I α (pureWeight (clk).m a R V S H (outgoing S H e))
      (y.z.1 - evaluate Y ((clk).parameters β y.ε y.z)) D)
    (he : ExternalSize Y I α (q.E-1) (Metric.closedBall (β,E) η))
    (hb : Forecast.EdgeBox a R β B F C V S H (carrier idx) γ M)
    (hphys : PhysicalScale a R α β E B T η (width K) V S H) :
    Adequate q (costFactor a β E B T) V K (.solved e tag y : Hist (M+1)) := by
  have hd := dynamics y hb
  have hq := (hd.estimates hphys (common_allowed S H u.extra)).2.1
  exact Adequate.of_trial y u hline hl hr hp hf hs hD hy hq he (hd.controls hphys)

end Kirchhoff.Weights.Phase.History
