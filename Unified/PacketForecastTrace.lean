module

public import Unified.PacketForecastData
public import Unified.PacketForecastMotion
public import Weights.ClusterForecastFlow

@[expose] public section

/-!
# Pointwise velocity and displacement through the whole period

Taking the absolute drag in the Gronwall estimate yields the
same constants as for the central forecast. The increment keeps
one power of the individual relative frequency.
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
variable {u v : ℝ}

theorem trace_bound (h : Data b M δ ε F) (hp : p.Regular M) (s : State σ r)
    (hi : i ∈ b.old) (q : Band (σ i) (r i)) (ht : u ∈ Set.Icc 0 p.duration) :
    ‖trace b p s i u q‖ ≤ factor M M * ‖s.z i q‖ := by
  have hv := signed_bound hp.control hp.time.2 (h.rate_le hi q) (h.drag_one hi q)
    (trace_damped hp.cont b s (h.positive i hi q)) ht
  change ‖trace b p s i u q‖ ≤ gain M * ‖trace b p s i 0 q‖ at hv
  rw [trace_zero] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (gain_le h.large) (norm_nonneg _))

theorem trace_increment (h : Data b M δ ε F) (hp : p.Regular M) (s : State σ r)
    (hi : i ∈ b.old) (q : Band (σ i) (r i))
    (ht : u ∈ Set.Icc 0 p.duration) (hv : v ∈ Set.Icc 0 p.duration) :
    ‖trace b p s i u q - trace b p s i v q‖ ≤
      ((1+M+2) * freq b q.val) * (factor M M * ‖s.z i q‖) * |u-v| := by
  have hΔ := signed_increment hp.control hp.time.2 (h.rate_le hi q) (h.drag_one hi q)
    (trace_damped hp.cont b s (h.positive i hi q)) ht hv
  change ‖trace b p s i u q - trace b p s i v q‖ ≤
    (|freq b q.val| * (1+M) + 2 * |drag b q.val|) *
      (gain M * ‖trace b p s i 0 q‖) * |u-v| at hΔ
  have hm := hp.control.pos.le
  have hρ := (h.slow i hi q).1
  rw [trace_zero,abs_of_pos hρ] at hΔ
  have hg := gain_pos M
  refine hΔ.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_
    (mul_le_mul_of_nonneg_right (gain_le h.large) (norm_nonneg _)) (by positivity)
    (by positivity)) (abs_nonneg _))
  linarith only [h.drag_le hi q]

theorem trace_change (h : Data b M δ ε F) (hp : p.Regular M) (s : State σ r)
    (hi : i ∈ b.old) (q : Band (σ i) (r i)) :
    ‖trace b p s i p.duration q - s.z i q‖ ≤ changeCap M * F i * ‖s.z i q‖ := by
  have hm := hp.control.pos.le
  have hT := hp.control.time
  have hh := trace_increment h hp s hi q (Set.right_mem_Icc.mpr hT)
    (Set.left_mem_Icc.mpr hT)
  rw [trace_zero,sub_zero,abs_of_nonneg hT] at hh
  have hf := factor_nonneg hm M
  have hu := (h.slow i hi q).1.le.trans (h.envelope i hi q)
  calc
    _ ≤ _ := hh
    _ ≤ ((1+M+2) * F i) * (factor M M * ‖s.z i q‖) * M :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (h.envelope i hi q) (by positivity)) (by positivity)) hp.time.2 hT (by positivity)
    _ = _ := by unfold changeCap; ring

theorem step_old (hi : i ∈ b.old) (P : Parameter → Orbit ι) (s : State σ r) :
    (step b P s).z i = trace b (P (view b s)) s i (P (view b s)).duration := by
  simp only [step,ite_eq_left hi]

end Kirchhoff.Unified.Forecast.Packet
