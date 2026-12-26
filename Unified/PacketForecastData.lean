module

public import Weights.ClusterForecast
public import Unified.ForecastMotion

@[expose] public section

/-!
# Uniform period data for an entire spectral ball

The frequency envelope F is used only for the old fourth moment.
The signed damping coordinate is bounded in absolute value on
the whole ball. Positivity is needed only almost everywhere under
the selected measure when obtaining the sign of the model cost.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster (Param Band Pair Packets)
open Finset MeasureTheory

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
    {b : Scale σ r} {s t : State σ r} {i : ι} {p : Orbit ι}
    {P Q : Parameter → Orbit ι} {K : Set Parameter}
    {ε F : ι → ℝ} {A B C δ M L : ℝ}


open Weights.Old.Period
open Damping.Transfer (small_shear)

structure Data (b : Scale σ r) (M δ : ℝ) (ε F : ι → ℝ) : Prop where
  large : Real.exp 1 ≤ M
  radius : 0 ≤ δ
  positive : ∀ i ∈ b.old, ∀ q : Band (σ i) (r i), 0 < q.val.1
  slow : ∀ i ∈ b.old, ∀ q : Band (σ i) (r i), Slow (2*M) (freq b q.val)
  shear : ∀ i ∈ b.old, ∀ q : Band (σ i) (r i), (q.val.2/(2*q.val.1))^2 ≤ (2*M)⁻¹
  oldDrag : ∀ i ∈ b.old, ∀ q : Band (σ i) (r i), |drag b q.val| ≤ δ
  envelope : ∀ i ∈ b.old, ∀ q : Band (σ i) (r i), freq b q.val ≤ F i
  cutoff : ∀ i ∈ b.old, ε i ≤ 1
  mass : ∑ i ∈ b.old, ε i ^ 4 ≤ 1
  motion : ∑ i ∈ b.old, F i * ε i ^ 4 ≤ δ

def Dissipative (b : Scale σ r) : Prop :=
  ∀ i ∈ b.old, ∀ᵐ q ∂b.ν i, 0 ≤ drag b q.val

structure Guide (b : Scale σ r) (P : Parameter → Orbit ι)
    (K : Set Parameter) (M δ L : ℝ) : Prop where
  regular : ∀ q ∈ K, (P q).Regular M
  move : ∀ x ∈ K, ∀ y ∈ K, Close (P x).period (P y).period (L * ‖x-y‖)
  damp : ∀ q ∈ K, ∀ i ∈ (P q).active, 0 ≤ b.d i ∧ b.d i ≤ δ
  apart : ∀ q ∈ K, Disjoint (P q).active b.old

theorem Guide.periods (h : Guide b P K M δ L) :
    Periods (fun x => (P x).period) K M L :=
  ⟨fun x hx => (h.regular x hx).valid, h.move⟩

theorem Data.one (h : Data b M δ ε F) : 1 ≤ M :=
  (Real.one_le_exp zero_le_one).trans h.large

theorem Data.rate_le (h : Data b M δ ε F) (hi : i ∈ b.old) (q : Band (σ i) (r i)) :
    |freq b q.val| ≤ 1 := by
  rw [abs_of_pos (h.slow i hi q).1]
  exact (h.slow i hi q).one (by linarith only [h.one])

theorem Data.drag_le (h : Data b M δ ε F) (hi : i ∈ b.old) (q : Band (σ i) (r i)) :
    |drag b q.val| ≤ freq b q.val := by
  have ha := h.positive i hi q
  have he : drag b q.val = freq b q.val * (q.val.2/(2*q.val.1)) := by
    unfold drag freq
    field_simp
  rw [he,abs_mul,abs_of_pos (h.slow i hi q).1]
  exact mul_le_of_le_one_right (h.slow i hi q).1.le
    (small_shear h.one (h.shear i hi q))

theorem Data.drag_one (h : Data b M δ ε F) (hi : i ∈ b.old) (q : Band (σ i) (r i)) :
    |drag b q.val| ≤ 1 :=
  (h.drag_le hi q).trans (le_of_abs_le (h.rate_le hi q))

end Kirchhoff.Unified.Forecast.Packet
