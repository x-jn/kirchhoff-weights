module

public import Unified.PacketLossRate
public import Weights.ClusterForecast

@[expose] public section

/-!
# Labelwise readings of the actual and forecast loss integrals

The forecast uses the periodic orbit at the central frequencies
and a full damped trajectory in each retained packet. We extend
the periodic velocities by zero at any missing active label.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Cascade (Label)
open Weights.Cluster (Band Param Packets phase second average average_apply dissipation)
open Forecast (Orbit)
open Forecast.Packet (Scale State trace)
open Finset MeasureTheory

variable {σ : Label → Param} {r : Label → ℝ} (b : Scale σ r)
    (p : Orbit Label) (s : State σ r) {A I : Finset Label}

abbrev Field (σ : Label → Param) (r : Label → ℝ) (I : Finset Label) :=
  Packets (fun i : I => σ i.val) (fun i : I => r i.val)

abbrev law (I : Finset Label) := fun i : I => b.ν i.val

abbrev scaled (I : Finset Label) : Field σ r I :=
  fun i => phase σ r b.ρ i.val

def sample (z : ℝ → Field σ r I) (i : Label) (t : ℝ) :=
  if hi : i ∈ I then rate (b.ν i) (phase σ r b.ρ i) (second (z t ⟨i,hi⟩)) else 0

private theorem apply_sum (J : Finset Label) (f : Label → ℝ → ℝ) (t : ℝ) :
    (∑ i ∈ J, f i) t = ∑ i ∈ J, f i t := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J h ih => rw [sum_insert h,sum_insert h,Pi.add_apply,ih]

theorem sample_sum (z : ℝ → Field σ r I) :
    (∑ i ∈ I, sample b z i) = fun t => dissipation (law b I) (scaled b I) (z t) := by
  funext t
  rw [apply_sum,← I.sum_attach,dissipation,Finset.mul_sum]
  change (∑ i : I, sample b z i.val t) = _
  exact sum_congr rfl fun i _ => by rw [sample,dite_eq_left i.property]; rfl

def padded (i : Label) : ℝ → ℝ :=
  if i ∈ p.active then p.v i else 0

def model (i : Label) (t : ℝ) :=
  if i ∈ b.old then rate (b.ν i) (phase σ r b.ρ i) (second (trace b p s i t))
  else density (b.d i) (padded p i t)

theorem model_active (h : Disjoint A b.old) {i : Label} (hi : i ∈ A) :
    model b p s i = fun t => density (b.d i) (padded p i t) := by
  funext t
  exact ite_eq_right (disjoint_left.mp h hi)

theorem model_retained {i : Label} (hi : i ∈ b.old) :
    model b p s i = fun t => rate (b.ν i) (phase σ r b.ρ i) (second (trace b p s i t)) := by
  funext t
  exact ite_eq_left hi

theorem model_old_sum (t : ℝ) :
    ∑ i ∈ b.old, model b p s i t = Forecast.Packet.passiveRate b p s t := by
  rw [Forecast.Packet.passiveRate,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [model_retained b p s hi]
  obtain ⟨f,hf,hq⟩ := rate_mean (b.ν i) (phase σ r b.ρ i) (second (trace b p s i t))
  rw [hf,average_apply,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  rw [hq,density,mul_assoc]
  rfl

theorem model_sum (h : Disjoint A b.old) (hp : p.active ⊆ A) :
    (∑ i ∈ A ∪ b.old, model b p s i) = fun t =>
      Damping.Arcs.rate p.active b.d p.v t + Forecast.Packet.passiveRate b p s t := by
  funext t
  rw [apply_sum,sum_union h,model_old_sum,Damping.Arcs.rate,Finset.mul_sum]
  congr 1
  rw [← sum_subset hp (f := fun i => model b p s i t) (by
    intro i hi hx
    simp [model_active b p s h hi,padded,hx,density])]
  refine sum_congr rfl fun i hi => ?_
  simp only [model_active b p s h (hp hi),padded,ite_eq_left hi,density,mul_assoc]

theorem padded_le {H U : ℝ} (hp : p.Regular H) (hu : 0 ≤ U) (hH : H ≤ U^2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 p.duration) (i : Label) :
    |padded p i t| ≤ U := by
  by_cases h : i ∈ p.active
  · rw [padded,ite_eq_left h]
    have h₁ : p.v i t ^ 2 ≤ Damping.Arcs.mass p.active p.v t :=
      single_le_sum (f := fun j => p.v j t ^ 2) (fun _ _ => sq_nonneg _) h
    exact le_of_sq_le_sq ((sq_abs _).trans_le
      (h₁.trans ((hp.kinetic t ht).trans hH))) hu
  simp [padded,h,hu]

end Kirchhoff.Unified.Stage.PacketLoss
