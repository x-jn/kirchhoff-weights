module

public import Weights.SlowPassive
public import Kirchhoff.Slow.PairedPassive
public import Kirchhoff.Slow.CutItinerary

@[expose] public section

/-! Exact trace invariance under any phase, sign or support used by the nominal marks. -/

noncomputable section

namespace Kirchhoff.Weights.WordTransfer

open Hyperbolic Modal Cascade Slow Slow.Chain Slow.Chain.Pattern
open Slow.PhysicalLift (Order)
open Slow.ArcWord (side)
open Slow.TripleFlight (initial times clock support)
open Slow.Estimate (Route)
open Certificate.Symbolic (AllRows)
open Paired (pastHits futureHits)

theorem trace_conjugate {A B M : End} (ha : Area A) (hb : Area B) (hm : Area M)
    (he : ∀ v, A (M v) = M (B v)) : tr A = tr B := by
  have hh := ha.cayley (M e₁)
  simp only [he, hb.cayley, hm.sub, hm.smul] at hh
  have hw := congrArg (fun v => wedge v (M (B e₂))) hh
  have hb' := (hm (B e₁) (B e₂)).trans ((hb e₁ e₂).trans wedge_basis)
  simp only [wedge_sub_left, wedge_smul_left, hb', mul_one] at hw
  linarith

theorem trace_phase {ι : Type*} [Fintype ι] {β T : ℝ} {H : ι → ℝ} {z : State ι}
    (hp : flow β H z T = z) (ht : 0 ≤ T) {e : ι → ℝ} (he : ∀ i, e i ^ 2 = 1)
    (ρ t : ℝ) :
    Hill.trace (Hill.profile β H (reflectPairs e (flow β H z t))) T ρ =
      tr (passiveTransfer β H z ρ T) := by
  rw [← passiveTransfer_trace _ _ _ _ ht, passiveTransfer_reflect he]
  exact trace_conjugate (passiveTransfer_area _ _ _ _ _) (passiveTransfer_area _ _ _ _ _)
    (passiveTransfer_area β H z ρ t) (passiveTransfer_period_conjugate hp ρ t)

variable {w : AllRows} {ε : ℝ} (D : Paired w ε)

def marked {x : Fin 4 → ℤ → Hyperbolic.Plane} (M : Marks w ε x) (i : Fin 4) (ρ : ℝ) :=
  Hill.trace (Hill.profile (1/2000) (Pattern.freq ε i) (M.physical i)) (M.T (vertexKey ε i)) ρ

def physicalTrace (j : Letter) (r : Route) (σ : Order) (n : ℕ) (ρ : ℝ) :=
  tr (passiveTransfer Flight.β (TripleFlight.freq σ (side j) (offset j) ε)
    (initial σ (side j) ε (D.value j r 0)) ρ
    (2 * clock (times (side j) (offset j) ε (D.value j r)) n))

theorem marked_eq (M : Marks w ε D.endpoints) (i : Fin 4) (ρ : ℝ) :
    marked M i ρ = tr (passiveTransfer Flight.β (Pattern.freq ε i)
      (Certificate.Physical.initial (D.endpoints i 0)) ρ
      (fullTime (Pattern.freq ε i) (D.endpoints i) (hits w ε i))) := by
  have hp := (D.vertices.shadow D.choices i).physical ((D.choices.ready i).positive 0)
  rw [marked, (M.nominal i).1]
  exact trace_phase (hp.2.eq.trans (flow_zero _ _ _)) hp.1.le (M.unit i) ρ (M.phaseTime i)

theorem physicalTrace_issuer (j : Letter) (σ : Order) (ρ : ℝ) :
    physicalTrace D j .issuer σ (pastHits j) ρ =
    tr (passiveTransfer Flight.β (before (dilation ε) j)
      (Certificate.Physical.initial (D.point j .issuer 0)) ρ
      (fullTime (before (dilation ε) j) (D.point j .issuer) (pastHits j))) := by
  have hf (k : Fin 2) : TripleFlight.freq σ (side j) (offset j) ε
      (support σ (side j) false k) = before (dilation ε) j k := by
    rw [TripleFlight.freq_support, active_before]
  rw [physicalTrace, D.clock_issuer, D.initial_issuer, passiveTransfer_lift _ hf]
  rfl

theorem physicalTrace_receiver (j : Letter) (σ : Order) (ρ : ℝ) :
    physicalTrace D j .receiver σ (futureHits w ε j) ρ =
    tr (passiveTransfer Flight.β (after (dilation ε) j)
      (Certificate.Physical.initial (D.point j .receiver 0)) ρ
      (fullTime (after (dilation ε) j) (D.point j .receiver) (futureHits w ε j))) := by
  have hf (k : Fin 2) : TripleFlight.freq σ (side j) (offset j) ε
      (support σ (side j) true k) = after (dilation ε) j k := by
    rw [TripleFlight.freq_support, active_after]
  rw [physicalTrace, D.clock_receiver, D.initial_receiver, passiveTransfer_lift _ hf]
  rfl

theorem marked_left (M : Marks w ε D.endpoints) (σ : Order) (ρ : ℝ) :
    marked M 0 ρ = physicalTrace D .F .issuer σ (pastHits .F) ρ := by
  rw [marked_eq D, physicalTrace_issuer]
  rfl

theorem marked_right (M : Marks w ε D.endpoints) (σ : Order) (ρ : ℝ) :
    marked M 1 ρ = physicalTrace D .F .receiver σ (futureHits w ε .F) ρ := by
  rw [marked_eq D, physicalTrace_receiver]
  rfl

theorem marked_next (M : Marks w ε D.endpoints) (σ : Order) (ρ : ℝ) :
    marked M 2 ρ = physicalTrace D .G .issuer σ (pastHits .G) ρ := by
  rw [marked_eq D, physicalTrace_issuer]
  rfl

end Kirchhoff.Weights.WordTransfer
