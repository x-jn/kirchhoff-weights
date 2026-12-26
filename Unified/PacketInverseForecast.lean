module

public import Unified.PacketInverseMatrix
public import Unified.PacketForecastPrediction
public import Weights.ClusterForecastInitial

@[expose] public section

/-!
# Restriction of the forecast to the centre of a retained packet

The full trajectory enters the parameter of each period. Only after
solving its packet equation do we restrict the map to its central point.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Cascade Cascade.Directions
open Stage.Restore.Clock.PacketSystem (observed)
open Weights.Cluster (central centre Param Band)
open Damping.Waits (incoming)
open Finset

variable {σ : Label → Param} {r : Label → ℝ} {b : Scale σ r}
    {i : Label} {K M n u : ℕ} {a R β H : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {P Q : Parameter → Orbit Label} {s : State σ r}

theorem Frame.retained_step (hb : Frame b a R β K M ω γ)
    (hi : i ∈ b.old) (hω : 0 < ω i)
    (hp : (leg b P Q s n u).Regular H) :
    asPair.symm (retainedPoint b (trajectory b P Q s n (u+1)) i) =
      observed a R β ω γ M i (leg b P Q s n u).coeff (leg b P Q s n u).duration
        (asPair.symm (retainedPoint b (trajectory b P Q s n u) i)) := by
  have ho : 0 < (centre σ r i).val.1 := by
    change 0 < (σ i).1
    rw [hb.point]
    exact hω
  have hw : (centre σ r i).val = Weights.Cluster.spectralParam β γ (ω i) := hb.point _
  rw [retainedPoint,retainedPoint,ite_eq_left hi,ite_eq_left hi,central,trajectory_retained hi,
    trace_op hp.cont b _ ho hp.control.time,hw,Damping.Clusters.Transfer.shear_eq,
    freq,hb.clock,observed,ofPairOp_apply,ContinuousLinearEquiv.apply_symm_apply,div_eq_mul_inv (ω i)]
  rfl

variable {O W I : ℕ} {q₀ : Parameter} {δ V η : ℝ} {ε : Label → ℝ}

theorem Prediction.retained_size (h : Prediction b P Q s O W I q₀ H δ V η ε)
    (hn : n ∈ Icc O (O+W)) (hu : u ≤ n+1+I) (hi : i ∈ b.old) :
    ‖asPair.symm (retainedPoint b (trajectory b P Q s n u) i)‖ ≤ ε i ^ 3 := by
  rw [retainedPoint,ite_eq_left hi,Weights.Old.norm_asPair_symm]
  exact h.pairs n hn u hu i hi (centre σ r i)

end Kirchhoff.Unified.Forecast.Packet
