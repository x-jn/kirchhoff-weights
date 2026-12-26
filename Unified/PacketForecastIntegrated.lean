module

public import Unified.PacketForecastCharge
public import Weights.ClusterForecastContinuous

@[expose] public section

/-!
# Integrability on the entire physical period

Joint continuity supplies continuity of each true passive
rate, hence the split integral formula including the low mark.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster (Param Band Pair Packets)
open Finset MeasureTheory

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
    {b : Scale σ r} {s t : State σ r} {i : ι} {p : Orbit ι}
    {P Q : Parameter → Orbit ι} {K : Set Parameter}
    {ε F : ι → ℝ} {A B C δ M L : ℝ}


open Damping.Arcs
open Weights.Cluster (second)

theorem continuous_rate (b : Scale σ r) (p : Orbit ι) (s : State σ r) :
    Continuous (passiveRate b p s) := by
  unfold passiveRate
  refine continuous_const.mul (continuous_finsetSum _ ?_)
  intro i _
  let d : C(Band (σ i) (r i),ℝ) :=
    ⟨fun q => drag b q.val, (continuous_subtypeVal.snd.mul continuous_const).div_const 2⟩
  have hv := second.continuous.comp (continuous_trace b p s i)
  have hh : Continuous (fun t => Weights.Cluster.average (b.ν i)
      (d * (second (trace b p s i t) * second (trace b p s i t)))) :=
    (Weights.Cluster.average (b.ν i)).continuous.comp (continuous_const.mul (hv.mul hv))
  simp only [sq]
  exact hh

theorem integrated (hp : p.Regular M) (b : Scale σ r) (s : State σ r) :
    let A := rate p.active b.d p.v
    let O := passiveRate b p s
    IntervalIntegrable A volume 0 p.duration ∧ IntervalIntegrable O volume 0 p.duration ∧
    IntervalIntegrable (fun t => A t + O t) volume 0 p.duration ∧
    charge b p s = loss p.active b.d p.v 0 p.duration +
      ∫ t in (0:ℝ)..p.duration, O t := by
  intro A O
  have ht := hp.control.time
  have ha : ContinuousOn A (Set.Icc 0 p.duration) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun i hi =>
      continuousOn_const.mul ((hp.velocity i hi).pow 2))
  have hA := ha.intervalIntegrable_of_Icc (μ := volume) ht
  have hO := (continuous_rate b p s).intervalIntegrable (μ := volume) 0 p.duration
  exact ⟨hA,hO,hA.add hO,intervalIntegral.integral_add hA hO⟩

end Kirchhoff.Unified.Forecast.Packet
