module

public import Unified.ForecastMotion
public import Unified.StageLoss

@[expose] public section

/-!
# The periodic charge in section coordinates

The active set on an edge can contain one more label than the
periodic reference. Extend the reference by zero at this label,
leaving the old damped traces unchanged. Only the rates on the two
individual intervals need to be continuous.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Arcs Finset Set MeasureTheory
open Kirchhoff.Unified.Forecast (Orbit State passiveV charge trace_solves)

variable {ι : Type*} [DecidableEq ι] {I J A : Finset ι} {β D M : ℝ}
    {ρ d : ι → ℝ} {x v : ι → ℝ → ℝ}

def modelV (b : Forecast.Scale ι) (p : Orbit ι) (s : State ι) (i : ι) : ℝ → ℝ :=
  if i ∈ p.active then p.v i else if i ∈ b.old then passiveV b p s i else 0

theorem rate_union (hd : Disjoint I J) (d : ι → ℝ) (v : ι → ℝ → ℝ) (t : ℝ) :
    rate (I ∪ J) d v t = rate I d v t + rate J d v t := by
  rw [rate,rate,rate,sum_union hd,mul_add]

omit [DecidableEq ι] in
theorem restricted_rate (h : IsArc I β ρ d x v (Icc 0 D)) (hj : J ⊆ I) :
    ContinuousOn (rate J d v) (Icc 0 D) := by
  unfold rate
  refine continuousOn_const.mul (continuousOn_finsetSum _ ?_)
  intro i hi
  have hc : ContinuousOn (v i) (Icc 0 D) :=
    fun t ht => (h t ht i (hj hi)).2.continuousWithinAt
  exact continuousOn_const.mul (hc.pow 2)

theorem loss_union (h : IsArc (I ∪ J) β ρ d x v (Icc 0 D))
    (hd : Disjoint I J) (hD : 0 ≤ D) :
    loss (I ∪ J) d v 0 D = loss I d v 0 D + loss J d v 0 D := by
  have hi := (restricted_rate h (J := I) Finset.subset_union_left).intervalIntegrable_of_Icc
    (μ := volume) hD
  have hj := (restricted_rate h (J := J) Finset.subset_union_right).intervalIntegrable_of_Icc
    (μ := volume) hD
  unfold loss
  simp_rw [rate_union hd]
  exact intervalIntegral.integral_add hi hj

variable {b : Forecast.Scale ι} {p : Orbit ι} {s : State ι}

theorem model_active (h : p.active ⊆ A) (hd : Disjoint A b.old) (s : State ι) (t : ℝ) :
    rate A b.d (modelV b p s) t = rate p.active b.d p.v t := by
  unfold rate
  congr 1
  calc
    _ = ∑ i ∈ p.active, b.d i * modelV b p s i t ^ 2 := by
      refine (sum_subset h ?_).symm
      intro i hi hn
      simp [modelV,hn,Finset.disjoint_left.mp hd hi]
    _ = _ := sum_congr rfl fun i hi => by rw [modelV,ite_eq_left hi]

theorem model_old (h : p.active ⊆ A) (hd : Disjoint A b.old)
    (s : State ι) {i : ι} (hi : i ∈ b.old) :
    modelV b p s i = passiveV b p s i := by
  have he : i ∉ p.active := fun he => Finset.disjoint_left.mp hd (h he) hi
  rw [modelV,ite_eq_right he,ite_eq_left hi]

theorem model_rate (h : p.active ⊆ A) (hd : Disjoint A b.old) (s : State ι) :
    rate (A ∪ b.old) b.d (modelV b p s) =
      fun t => rate p.active b.d p.v t + rate b.old b.d (passiveV b p s) t := by
  funext t
  rw [rate_union hd,model_active h hd]
  congr 1
  unfold rate
  exact congrArg (4 * ·) (sum_congr rfl fun i hi => by rw [model_old h hd s hi])

theorem model_loss (h : p.active ⊆ A) (hd : Disjoint A b.old) (s : State ι) :
    loss (A ∪ b.old) b.d (modelV b p s) 0 p.duration = charge b p s := by
  rw [loss,model_rate h hd]
  rfl

theorem model_continuous (h : p.active ⊆ A) (hd : Disjoint A b.old)
    (hp : p.Regular M) (s : State ι) :
    ContinuousOn (rate (A ∪ b.old) b.d (modelV b p s)) (Icc 0 p.duration) := by
  rw [model_rate h hd]
  refine (hp.active_rate b).add ?_
  unfold rate
  refine continuousOn_const.mul (continuousOn_finsetSum _ ?_)
  intro i _
  have hc : ContinuousOn (passiveV b p s i) (Icc 0 p.duration) :=
    fun t ht => (trace_solves hp.cont b s i t ht).2.continuousWithinAt
  exact continuousOn_const.mul (hc.pow 2)

end Kirchhoff.Unified.Stage.Loss
