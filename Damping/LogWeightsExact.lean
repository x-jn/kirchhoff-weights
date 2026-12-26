module

public import Damping.LogWeightsIterated
public import Damping.PowersApplications
public import Unified.ZeroEnergy

@[expose] public section

/-!
# Joint logarithmic and Gevrey order tests on one solution

A single negative implication at an iterated-log weight gives a single
witness for both open ranges. Nonmembership at the two endpoints and
below uses only positive solvability and uniqueness.
-/

noncomputable section

open Set Real MeasureTheory Kirchhoff

namespace Damping.LogWeights

variable {δ σ s r p T : ℝ} {a b : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {φ : ℝ → ℝ}

theorem SupercriticalString.data_eq (h : SupercriticalString δ σ a b T u v) :
    Threshold.Zero.data (String.wave u 0) = a ∧
      Threshold.Zero.data (velocity (String.wave u) 0) = b := by
  obtain ⟨_,hs,_,_,hc,_⟩ := h
  constructor
  · funext n
    cases n with
    | zero => exact hs.1.symm
    | succ n => exact (hc n).1
  · funext n
    cases n with
    | zero => exact hs.2.1.symm
    | succ n => exact (hc n).2

theorem SupercriticalString.allData_iff (h : SupercriticalString δ σ a b T u v) :
    Weights.AllData φ (String.wave u 0) (velocity (String.wave u) 0) ↔
      String.AllWeights φ a b := by
  rw [← Threshold.Zero.allWeights_iff,h.data_eq.1,h.data_eq.2]

theorem SupercriticalString.energy_iff (h : SupercriticalString δ σ a b T u v) :
    Weights.InitialEnergy φ r (String.wave u 0) (velocity (String.wave u) 0) ↔
      HasData Measure.count (fun n : ℕ => (n : ℝ)) (fun x => r * φ x) a b := by
  rw [Threshold.Zero.initialEnergy_iff,h.data_eq.1,h.data_eq.2]
  obtain ⟨hT,_,_,_,_,_,_,_,hd,_⟩ := h
  have h₀ := hd 0 (left_mem_Ico.mpr hT) 0
  exact ⟨fun h => h.2.2, fun h => ⟨h₀.1.1,h₀.2.1,h⟩⟩

theorem SupercriticalString.log_necessary (h : SupercriticalString δ σ a b T u v)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hr : 0 < r)
    (he : Weights.InitialEnergy (criticalWeight σ p (max 4 (2*p))) r
      (String.wave u 0) (velocity (String.wave u) 0)) :
    1 < p := by
  have hd := h.energy_iff.mp he
  obtain ⟨_,hs,hb,hw,_⟩ := h
  have hφ : Weight (weight σ) := ⟨weight_mono hlt.le,fun _ hx => weight_nonneg hx⟩
  by_contra! hp
  exact hs.no_unique_global hb (Powers.log_weight_global hδ hσ hlt hp Powers.string_law
    (measurable_of_countable _) Nat.cast_nonneg (hw.implications hφ).1 ⟨r,hr,hd⟩)

/-- For this solution all positive radii work exactly in the open
ranges. The last assertion also allows all polynomial factors. -/
theorem exact_log_and_gevrey_of_negative
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hneg : NegativeCase (Powers.power δ σ) (iteratedWeight σ 2)) :
    ∃ a b T u v, SupercriticalString δ σ a b T u v ∧
      (∀ s r : ℝ, 0 < s → 0 < r →
        (Moment (String.wave u 0) (velocity (String.wave u) 0) s r ↔ Powers.critical σ < s)) ∧
      (∀ p r : ℝ, 0 < r → (Weights.InitialEnergy (criticalWeight σ p (max 4 (2*p))) r
        (String.wave u 0) (velocity (String.wave u) 0) ↔ 1 < p)) ∧
      ∀ p : ℝ, Weights.AllData (criticalWeight σ p (max 4 (2*p)))
        (String.wave u 0) (velocity (String.wave u) 0) ↔ 1 < p := by
  obtain ⟨a,b,T,u,v,h,hw⟩ := all_log_orders_of_negative hδ hσ hlt hneg
  refine ⟨a,b,T,u,v,h,fun _ _ hs hr => h.moment_iff hδ hσ hlt hs hr,?_,?_⟩
  · intro p r hr
    exact ⟨h.log_necessary hδ hσ hlt hr, fun hp => h.energy_iff.mpr
      (((hw p hp).implications (Powers.shifted_weight hlt.le p)).2 r hr)⟩
  · intro p
    rw [h.allData_iff]
    refine ⟨fun hall => ?_, hw p⟩
    exact h.log_necessary hδ hσ hlt one_pos (h.energy_iff.mpr
      ((hall.implications (Powers.shifted_weight hlt.le p)).2 1 one_pos))

end Damping.LogWeights
