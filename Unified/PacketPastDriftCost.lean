module

public import Unified.PacketSampleOffset

@[expose] public section

/-!
# Cost of both coordinates of a packet parameter

The time multiplier and the damping of a retained active centre
are controlled by the same edge weight. Passive damping does not
appear in the derivative of the active energy parameter.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster

open MeasureTheory Finset Set
open Damping.Arcs (Control factor factor_nonneg)

def packetDrift (H T C : ℝ) : ℝ :=
  max (driftPrice H T C) ((driftPrice H T C + 4*T) * (3*(factor H T*H)^2))

variable {H T C ρ w t : ℝ}

theorem packetDrift_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hC : 0 ≤ C) :
    0 ≤ packetDrift H T C :=
  (driftPrice_nonneg hH hT hC).trans (le_max_left ..)

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
    {A : Finset ι} {p z : Packets σ r}

theorem active_cost_le (hH : 0 ≤ H) (T : ℝ) (hA : A.card ≤ 3)
    (ha : ∀ j, ‖central z j‖ ≤ H) :
    activeCost A H T z ≤ 3*(factor H T*H)^2 := by
  have hf := factor_nonneg hH T
  unfold activeCost
  refine (sum_le_sum (s := A) (fun j _ => pow_le_pow_left₀
    (mul_nonneg hf (norm_nonneg _)) (mul_le_mul_of_nonneg_left (ha j) hf) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (sq_nonneg _)

theorem heat_cost_le (z : Packets σ r) (H T : ℝ)
    (hd : ∀ j ∈ A, |(central p j).2| ≤ 2*w) :
    heatCost A H T p z ≤ 4*w*activeCost A H T z := by
  unfold heatCost activeCost
  rw [show (4:ℝ)*w = 2*(2*w) by ring,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [Finset.mul_sum]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hd j hj) (sq_nonneg _)

private theorem second_bound {d E P Q : ℝ}
    (hd : 0 ≤ d) (hρ : 0 ≤ ρ) (hw : ρ ≤ w) (hP : 0 ≤ P)
    (hE : E ≤ 4*w*P) (hQ : P ≤ Q) (ht : t ∈ Icc 0 T) :
    (d*ρ*P+E)*t ≤ w*((d*T+4*T)*Q) := by
  have hw₀ := hρ.trans hw
  refine le_trans (b := (d*w*P + 4*w*P)*T)
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw hd) hP) hE) ht.2 ht.1 (by positivity)) ?_
  have hT := ht.1.trans ht.2
  rw [show (d*w*P + 4*w*P)*T = w*((d*T+4*T)*P) by ring]
  gcongr

variable [Fintype ι] {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {Z : ℝ → Packets σ r} {β : ℝ} {ε : ι → ℝ}

theorem OnArc.parameter_drift (h : OnArc ν β (phase σ r ρ) Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : dissipative ν (phase σ r ρ))
    (hσ : ∀ j, 0 ≤ (σ j).2 * ρ)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hr : ∀ j, 1 ≤ r j)
    (hu : ∀ j, |(σ j).1| ≤ C*r j)
    (ha : ∀ j, ‖central (Z 0) j‖ ≤ H)
    (ho : ∀ j, ‖oscillation (Z 0) j‖ ≤ 2*tolerance (r j))
    (hp : ∀ j ∉ A, ‖central (Z 0) j‖ ≤ 2*ε j)
    (he : ∀ j, tolerance (r j) ≤ ε j) (hε : ∀ j, ε j ≤ 1)
    (hm : ∑ j, r j * ε j ≤ 1) (hA : A.card ≤ 3)
    (hw : ρ ≤ w) (hdrag : ∀ j ∈ A, |(σ j).2 * ρ| ≤ 2*w)
    (ht : t ∈ Icc 0 T) :
    dist (reading ν A β (Z 0)) (reading ν A β (Z t)) ≤ w * packetDrift H T C := by
  have hT := ht.1.trans ht.2
  have hs := hρ.trans hw
  rw [dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  refine max_le ?_ ?_
  · have hx := h.offset_drift hc hd hσ hC hρ h₁ hr hu ha ho hp he hε hm ht
    rw [mul_comm] at hx

    exact hx.trans (mul_le_mul hw (le_max_left ..) (driftPrice_nonneg hc.pos.le hT hC) hs)
  have hv := (h.drift hc hd hσ
    (fun j => Filter.Eventually.of_forall (phase_oscillation σ r ρ j)) ht
    (left_mem_Icc.mpr hT) A).2
  rw [sub_zero,abs_of_nonneg ht.1] at hv
  have hd₀ := fluxPrice_nonneg hc.pos.le hT hC
  have hP : 0 ≤ activeCost A H T (Z 0) := sum_nonneg fun _ _ => sq_nonneg _
  have hQ := active_cost_le hc.pos.le T hA ha
  have hE := heat_cost_le (p := phase σ r ρ) (Z 0) H T (A := A) (w := w) hdrag
  have hS := sigmaCost_le hc.pos.le hT hC hρ h₁ hr hu ha ho hp he hε hm
  refine hv.trans ((mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hS hP) le_rfl) ht.1).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) hs)
  exact second_bound (by positivity) hρ hw hP hE hQ ht

end Kirchhoff.Weights.Cluster
