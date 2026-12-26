module

public import Weights.ClusterForecastMoment

@[expose] public section

/-!
# The first-order energy contribution to the parameter change

The coefficient of the energy discrepancy is exactly one. The
remaining two moment corrections cost a small summable factor,
uniformly in the support.
-/

noncomputable section

namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster MeasureTheory Finset
open scoped Classical

variable {ι : Type*} {σ : ι → Param} {r ε : ι → ℝ}
    {b : Scale σ r} {s : State σ r} {I : Finset ι} {A : Finset I}
    {z : I → Pair} {h : Slice σ r I} {H W J : ℝ}

theorem component_small (hI : b.old ⊆ I) (he : ∀ j ∈ I, ε j ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ j ∈ b.old, ‖s.z j‖ ≤ ε j) (h₁ : ∑ j : I, ε j.val ≤ 1) :
    |component b Prod.fst s.z| ≤ 1 := by
  calc
    _ ≤ ∑ j ∈ b.old, ε j := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
      intro j hj
      rw [← Real.norm_eq_abs]
      have hh (q : Band (σ j) (r j)) : ‖(s.z j q).1 ^ 2‖ ≤ ε j := by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
        have ha := ((fst_le _).trans ((s.z j).norm_coe_le_norm q)).trans (hs j hj)
        exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans
          (by rw [sq]; exact mul_le_of_le_one_right (he _ (hI hj)).1 (he _ (hI hj)).2)
      simpa using norm_integral_le_of_norm_le_const (μ := b.ν j)
        (f := fun q => (s.z j q).1^2) (Filter.Eventually.of_forall hh)
    _ ≤ ∑ j : I, ε j.val := by
      rw [sum_coe_sort I ε]
      exact sum_le_sum_of_subset_of_nonneg hI fun i hi _ => (he i hi).1
    _ ≤ _ := h₁

def shiftCost (β H : ℝ) := (4 + |β|) * (2 * H + 12)

theorem shiftCost_one (β : ℝ) (hH : 0 ≤ H) : 1 ≤ shiftCost β H :=
  one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg β]) (by linarith)

theorem parameters_as_values (b : Scale σ r) (A : Finset I) (z : I → Pair) (h : Slice σ r I) :
    let ν := fun j : I => b.ν j.val
    parameters ν A b.β z h =
      values b.β (energy ν b.β z h) (externalX ν A z h) (externalV ν A z h) := by
  intro ν
  unfold parameters values potential Damping.Arcs.potential
  apply Prod.ext
  · rfl
  dsimp only
  ring

theorem view_shift (hI : b.old ⊆ I) (hA : ∀ j ∈ A, j.val ∉ b.old)
    (he : ∀ j ∈ I, ε j ∈ Set.Icc (0:ℝ) 1)
    (hh : ∀ j : I, ‖h j‖ ≤ ε j.val) (hs : ∀ j ∈ b.old, ‖s.z j‖ ≤ ε j)
    (hH : 0 ≤ H) (ha : ∀ j ∈ A, ‖z j‖ ≤ H ∧ ‖h j‖ ≤ ε j.val * W)
    (hp : ∀ j : I, j ∉ A → ‖z j‖ ≤ ε j.val ∧
      ‖z j - retainedPoint b s j.val‖ ≤ W)
    (hW : 0 ≤ W) (hu : W ≤ 1) (hm : ∀ j : I, ‖h j - residual b s I j‖ ≤ W)
    (hE : |energy (fun j : I => b.ν j.val) b.β z h - s.energy| ≤ J * W)
    (ht : shiftCost b.β H * (∑ j : I, ε j.val) ≤ 1) :
    dist (view b s) (parameters (fun j : I => b.ν j.val) A b.β z h) ≤ W * (J + 1) := by
  let ν := fun j : I => b.ν j.val
  let t := (2 * H + 12) * (∑ j : I, ε j.val) * W
  have hx := moment_shift hI hA he hh hs hH ha hp hW hm
  have ht₀ := (abs_nonneg _).trans hx.1
  have hsum : 0 ≤ ∑ j : I, ε j.val := sum_nonneg fun j _ => (he j.val j.property).1
  have hsum₁ := (le_mul_of_one_le_left hsum (shiftCost_one b.β hH)).trans ht
  have hx₀ := component_small hI he hs hsum₁
  have hlim : (4 + |b.β|) * t ≤ W := by
    rw [show (4 + |b.β|) * t = shiftCost b.β H * (∑ j : I, ε j.val) * W by
      unfold t shiftCost; ring]
    exact mul_le_of_le_one_left hW ht
  have htx : t ≤ 1 := (le_mul_of_one_le_left ht₀
    (show 1 ≤ 4 + |b.β| by linarith [abs_nonneg b.β])).trans (hlim.trans hu)
  have hb : |externalX ν A z h| ≤ 2 := by
    have ht₁ : |externalX ν A z h - component b Prod.fst s.z| ≤ 1 := hx.1.trans htx
    have hc := abs_sub_le (externalX ν A z h) (component b Prod.fst s.z) 0
    rw [sub_zero,sub_zero] at hc
    linarith only [hc,ht₁,hx₀]
  rw [dist_comm,dist_eq_norm,parameters_as_values,view]
  refine (values_change hb (hx₀.trans one_le_two)).trans ?_
  refine (add_le_add (add_le_add hE hx.2)
    (mul_le_mul_of_nonneg_left hx.1 (by positivity))).trans ?_
  calc
    _ = J * W + (4 + |b.β|) * t := by unfold t; ring
    _ ≤ J * W + W := add_le_add le_rfl hlim
    _ = _ := by ring

end Kirchhoff.Unified.Forecast.Packet
