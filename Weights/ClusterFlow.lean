module

public import Weights.ClusterExistence

@[expose] public section

/-!
# Continuous dependence of the nonlinear packet flow

Use the finite-window energy bound followed by the equation for
differences in the sup norm. The stopping times need only be
continuous and stay in the chosen forward window.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Set Real Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ν j)]
  {β t T : ℝ} {p : Curves Ω}

theorem continuous_coefficient (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (β : ℝ) : Continuous (coefficient ν β) := by
  unfold coefficient
  simp_rw [strain_zero]
  refine continuous_const.add (continuous_finsetSum _ ?_)
  intro j _
  have hj : Continuous (fun z : Curves Ω => z j) := continuous_apply j
  have hx := (first (Ω := Ω j)).continuous.comp hj
  exact (average (ν j)).continuous.comp (hx.mul hx)

theorem continuous_energy (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (β : ℝ) : Continuous (energy ν β 0) :=
  energy_continuous ν β (z := fun _ : Curves Ω => 0) (h := id)
    (fun _ => continuous_const) continuous_apply

omit [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)] in
theorem continuous_sensitivity (β : ℝ) (p : Curves Ω) : Continuous (sensitivity β p) := by
  unfold sensitivity
  fun_prop

variable (hβ : 0 ≤ β) (hp : dissipative ν p) (hT : 0 ≤ T)

def flow (z : Curves Ω) : ℝ → Curves Ω :=
  (exists_arc hβ hp z hT).choose

@[simp] theorem flow_zero (z : Curves Ω) : flow hβ hp hT z 0 = z :=
  (exists_arc hβ hp z hT).choose_spec.1

theorem flow_solves (z : Curves Ω) : OnArc ν β p (flow hβ hp hT z) (Icc 0 T) :=
  (exists_arc hβ hp z hT).choose_spec.2

def ceiling (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (β : ℝ) (p : Curves Ω) (T : ℝ) (z : Curves Ω) :=
  ‖z‖ * exp (speed β p (energy ν β 0 z) * T)

theorem continuous_ceiling (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (β : ℝ) (p : Curves Ω) (T : ℝ) : Continuous (ceiling ν β p T) := by
  have he := continuous_energy ν β
  unfold ceiling speed
  fun_prop

theorem flow_bound (z : Curves Ω) (ht : t ∈ Icc 0 T) :
    ‖flow hβ hp hT z t‖ ≤ ceiling ν β p T z :=
  (flow_solves hβ hp hT z).norm_le hβ hp (by rw [flow_zero]) (by rw [flow_zero]) le_rfl ht

theorem flow_difference (z w : Curves Ω) (ht : t ∈ Icc 0 T) :
    ‖flow hβ hp hT z t - flow hβ hp hT w t‖ ≤
      ‖z-w‖ * exp (sensitivity β p (max (ceiling ν β p T z) (ceiling ν β p T w)) * T) := by
  have h := (flow_solves hβ hp hT z).difference (flow_solves hβ hp hT w)
    (fun _ hu => (flow_bound hβ hp hT z hu).trans (le_max_left _ _))
    (fun _ hu => (flow_bound hβ hp hT w hu).trans (le_max_right _ _)) ht
  rw [flow_zero, flow_zero, sub_zero] at h
  have hz : 0 ≤ ceiling ν β p T z := by unfold ceiling; positivity
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 (sensitivity_nonneg β p (hz.trans (le_max_left _ _)))))
    (norm_nonneg _))

theorem flow_continuous {X : Type*} [TopologicalSpace X] {z : X → Curves Ω} {d : X → ℝ}
    (hz : Continuous z) (hd : Continuous d) (hd' : ∀ x, d x ∈ Icc 0 T) :
    Continuous (fun x => flow hβ hp hT (z x) (d x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let f := flow hβ hp hT
  let R := ceiling ν β p T
  let B := fun y => ‖z y - z x‖ * exp (sensitivity β p (max (R (z y)) (R (z x))) * T)
    + ‖f (z x) (d y) - f (z x) (d x)‖
  have hc : Continuous (fun y => f (z x) (d y)) :=
    (flow_solves hβ hp hT (z x)).continuousOn.comp_continuous hd hd'
  have hR := (continuous_ceiling ν β p T).comp hz
  have hL := (continuous_sensitivity β p).comp (hR.max (continuous_const (y := R (z x))))
  have hB : Continuous B :=
    ((hz.sub continuous_const).norm.mul (hL.mul continuous_const).rexp).add
      (hc.sub continuous_const).norm
  have hBx : B x = 0 := by simp [B]
  have hlim : Tendsto B (𝓝 x) (𝓝 0) := hBx ▸ hB.tendsto x
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) ?_ hlim)
  intro y
  have h := dist_triangle (f (z y) (d y)) (f (z x) (d y)) (f (z x) (d x))
  simp only [dist_eq_norm] at h
  exact h.trans (add_le_add (flow_difference hβ hp hT (z y) (z x) (hd' y)) le_rfl)

theorem flow_loss (z : Curves Ω) (ht : t ∈ Icc 0 T) :
    loss ν p (flow hβ hp hT z) 0 t =
      energy ν β 0 z - energy ν β 0 (flow hβ hp hT z t) := by
  have h := ((flow_solves hβ hp hT z).mono (Icc_subset_Icc_right ht.2)).energy_balance ht.1
  rw [flow_zero] at h
  exact eq_sub_of_add_eq' h

theorem flow_loss_continuous {X : Type*} [TopologicalSpace X]
    {z : X → Curves Ω} {d : X → ℝ} (hz : Continuous z)
    (hd : Continuous d) (hd' : ∀ x, d x ∈ Icc 0 T) :
    Continuous (fun x => loss ν p (flow hβ hp hT (z x)) 0 (d x)) := by
  have he := continuous_energy ν β
  refine ((he.comp hz).sub (he.comp (flow_continuous hβ hp hT hz hd hd'))).congr ?_
  exact fun x => (flow_loss hβ hp hT (z x) (hd' x)).symm

end Kirchhoff.Weights.Cluster
