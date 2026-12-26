module

public import Unified.FactorsSchedule

@[expose] public section

/-!
# Applying one waiting family to the string or to entire intervals

The nearest integers and all choices from every dispersed family
of windows use the same cap and offset. Only the initial scale may
depend on the periodic array or on the displacement allowance.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Factors Filter Set
open Weights.Coupled

variable {γ φ : ℝ → ℝ} {a f g lo hi A L : ℝ} {k K p : ℕ} [NeZero p]
    {σ : Type*} {F : PassiveRoute.Family σ} {z : Param p}

theorem WindowBounds.rounded (h : WindowBounds γ φ a f g lo hi A L k)
    (H : Chosen F a f g lo hi K z) :
    let W := Ω a f g (factors z)
    ∀ᶠ N : ℕ in atTop, 1 ≤ (N:ℝ) ∧ ∃ e : Label ↪ ℕ,
      (∀ i, e i = Frequencies.index N W i) ∧
      (∀ i, Kirchhoff.freq (e i) = (Frequencies.ω N W i : ℝ)) ∧
      ReadingBounds γ φ a N A L k (fun i => Kirchhoff.freq (e i)) := by
  intro W
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [H.admissible,ht.eventually (h (1/2))] with N hN hw
  let v := fun i => Kirchhoff.freq (hN.embedding i)
  refine ⟨hw.1,hN.embedding,fun _ => rfl,hN.freq_embedding,
    hw.2 p _ H.box_mem v v (fun i => ?_) (fun i => ?_)⟩
  · rw [show v i = _ from hN.freq_embedding i]
    exact hN.rounding i
  · rw [sub_self,abs_zero]
    exact zero_le_one

theorem WindowBounds.points (h : WindowBounds γ φ a f g lo hi A L k)
    (H : Chosen F a f g lo hi K z) (D : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ w : Label → ℝ,
      (∀ i, |w i - R * Ω a f g (factors z) i| ≤ D) →
      ∀ i y, |y - w i| ≤ 1 →
        1 ≤ y ∧ y ≤ A * Damping.Waits.freq R a i.1 ∧
        Damping.Waits.freq R a i.1 ≤ L * y ∧
        ∀ m, i ∈ activeAt m → y ≤ A * Damping.Waits.freq R a (m/4) := by
  classical
  filter_upwards [h D] with R hr w hw i y hy
  let v := Function.update w i y
  have hv (j) : |v j - w j| ≤ 1 := by
    by_cases hj : j = i
    · simpa only [hj,v,Function.update_self] using hy
    simp [v,Function.update_of_ne hj]
  have hc := hr.2 p _ H.box_mem w v hw hv
  have eq : v i = y := Function.update_self ..
  rw [← eq]
  exact ⟨(hc.1 i).1,(hc.1 i).2.1,(hc.1 i).2.2,fun m hm => hc.2.1 m i hm⟩

end Kirchhoff.Unified.Select
