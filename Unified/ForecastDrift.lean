module

public import Unified.ForecastMass

@[expose] public section

/-!
# Quantitative parameter drift and the change of reading

Only the omitted passive coordinates are charged at a change of
reading. No loss is subtracted at the shared node.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Finset

variable {ι : Type*} {I J : Finset ι} {s t : State ι} {β r A B C D : ℝ} {ε ρ : ι → ℝ}

def pace (β A B C : ℝ) := A + (2 + |β| + (1 + B^2)) * ((B+1)*C)

theorem pace_nonneg (β : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ pace β A B C := by
  unfold pace
  positivity

theorem parameter_step (β : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h0 : ∀ i ∈ I, ‖s.z i‖ ≤ ε i ^ 2)
    (h1 : ∀ i ∈ I, ‖t.z i‖ ≤ B * ε i ^ 2)
    (hΔ : ∀ i ∈ I, ‖t.z i - s.z i‖ ≤ C * ρ i * ε i ^ 2)
    (hs : ∑ i ∈ I, ε i ^ 4 ≤ 1)
    (hρ : ∑ i ∈ I, ρ i * ε i ^ 4 ≤ r)
    (hE : |t.energy-s.energy| ≤ A*r) :
    ‖parameter I β t - parameter I β s‖ ≤ pace β A B C * r := by
  have hX : |component I Prod.fst t.z| ≤ 1 + B^2 := by
    rw [abs_of_nonneg (component_nonneg ..)]
    exact (component_le _ fst_le h1 hs).trans (le_add_of_nonneg_left zero_le_one)
  have hY : |component I Prod.fst s.z| ≤ 1 + B^2 := by
    rw [abs_of_nonneg (component_nonneg ..)]
    have hh := component_le Prod.fst fst_le (B := 1) (x := s.z) (by simpa using h0) hs
    rw [one_pow] at hh
    exact hh.trans (le_add_of_nonneg_right (sq_nonneg _))
  have hΔX := component_change Prod.fst fst_le (fun _ _ => rfl) hB hC h1 h0 hΔ hρ
  have hΔV := component_change Prod.snd snd_le (fun _ _ => rfl) hB hC h1 h0 hΔ hρ
  exact (values_change hX hY).trans ((add_le_add (add_le_add hE hΔV)
    (mul_le_mul_of_nonneg_left hΔX (by positivity))).trans_eq (by unfold pace; ring))

theorem mass_budget (f : (ℝ × ℝ) → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖)
    (I : Finset ι) (s : State ι) :
    component I f s.z ≤ ∑ i ∈ I, ‖s.z i‖ ^ 2 := by
  refine sum_le_sum fun i _ => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf (s.z i)) 2

section
variable [DecidableEq ι]

theorem omitted_component (hI : I ⊆ J) (hz : ∀ i ∈ I, s.z i = t.z i)
    (f : (ℝ × ℝ) → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖)
    (hD : ∑ i ∈ J \ I, ‖t.z i‖ ^ 2 ≤ D) :
    |component I f s.z - component J f t.z| ≤ D := by
  have he : component I f s.z = component I f t.z :=
    sum_congr rfl fun i hi => by rw [hz i hi]
  have hs : component J f t.z = component (J \ I) f t.z + component I f t.z :=
    (sum_sdiff hI).symm
  rw [he,hs,show component I f t.z - (component (J \ I) f t.z + component I f t.z) =
    - component (J \ I) f t.z by ring,abs_neg,abs_of_nonneg (component_nonneg ..)]
  exact (mass_budget f hf _ _).trans hD

theorem parameter_jump (β : ℝ) (hI : I ⊆ J) (hz : ∀ i ∈ I, s.z i = t.z i)
    (hE : s.energy = t.energy)
    (ht : ∑ i ∈ J, ‖t.z i‖ ^ 2 ≤ 1)
    (hD : ∑ i ∈ J \ I, ‖t.z i‖ ^ 2 ≤ D) :
    ‖parameter I β s - parameter J β t‖ ≤ (3 + |β|) * D := by
  have hX : |component I Prod.fst s.z| ≤ 1 := by
    rw [abs_of_nonneg (component_nonneg ..)]
    refine (mass_budget _ fst_le _ _).trans ?_
    have hb : ∑ i ∈ I, ‖t.z i‖ ^ 2 ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => sq_nonneg _)).trans ht
    exact (sum_congr rfl (fun i hi => by rw [hz i hi])).trans_le hb
  have hY : |component J Prod.fst t.z| ≤ 1 := by
    rw [abs_of_nonneg (component_nonneg ..)]
    exact (mass_budget _ fst_le _ _).trans ht
  have hΔX := omitted_component hI hz Prod.fst fst_le hD
  have hΔV := omitted_component hI hz Prod.snd snd_le hD
  unfold parameter
  rw [hE]
  refine (values_change hX hY).trans ?_
  rw [sub_self, abs_zero,zero_add]
  exact (add_le_add hΔV (mul_le_mul_of_nonneg_left hΔX (by positivity))).trans_eq (by ring)

end

theorem parameter_initial (β E : ℝ)
    (hs : ∑ i ∈ I, ‖s.z i‖ ^ 2 ≤ D) (hD : D ≤ 1) :
    ‖parameter I β s - (β,E)‖ ≤ |s.energy-E| + (3 + |β|) * D := by
  have hm (f : (ℝ × ℝ) → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖) :
      |component I f s.z| ≤ D := by
    rw [abs_of_nonneg (component_nonneg ..)]
    exact (mass_budget _ hf _ _).trans hs
  have h := values_change (β := β) (E := s.energy) (E' := E) (V := component I Prod.snd s.z)
    (W := 0) ((hm _ fst_le).trans hD) (show |(0 : ℝ)| ≤ 1 by norm_num)
  rw [show values β E 0 0 = (β,E) by simp [values, Damping.Arcs.potential],
    sub_zero, sub_zero] at h
  exact h.trans ((add_le_add (add_le_add le_rfl (hm _ snd_le))
    (mul_le_mul_of_nonneg_left (hm _ fst_le) (by positivity))).trans_eq (by ring))

end Kirchhoff.Unified.Forecast
