module

import Solution

noncomputable section

open Set Real MeasureTheory

namespace Damping.LogWeights.Checks

variable {δ σ p : ℝ}

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    Waits.criterion (Powers.power δ σ) (weight σ) < ⊤ :=
  Powers.integral_common_finite hδ hσ hlt

example (σ : ℝ) :
    IntegrableOn (fun x => weight σ x * x ^ (2*σ-2)) (Ioi 1) ∧
      (∫ x in Ioi (1 : ℝ), weight σ x * x ^ (2*σ-2)) = 1/4 :=
  common_weight_mass σ

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    Waits.criterion (Powers.power δ σ) (criticalWeight σ 1 4) = ⊤ := by
  simpa only [max_eq_left (by norm_num : 2 * (1:ℝ) ≤ 4)] using
    (Powers.integral_log_weight hδ hσ hlt 1).mpr le_rfl

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (p : ℝ) :
    Waits.criterion (Powers.power δ σ) (criticalWeight σ p (max 4 (2*p))) = ⊤ ↔ p ≤ 1 :=
  Powers.integral_log_weight hδ hσ hlt p

example (p : ℝ) :
    RegularDamping (damping p) ∧
    (Waits.criterion (damping p) (fun _ => 0) = ⊤ ↔ p ≤ 1/2) :=
  ⟨regular_damping p, Powers.integral_log_damping p⟩

example : Powers.EverySmoothWave (damping (1/2)) :=
  Powers.log_damping_wave le_rfl

example (hneg : 1/2 < p → NegativeCase (damping p) (fun _ => 0)) :
    Powers.EverySmoothWave (damping p) ↔ p ≤ 1/2 :=
  Powers.log_damping_wave_iff_of_negative hneg

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hneg : 1 < p → NegativeCase (Powers.power δ σ) (criticalWeight σ p (max 4 (2*p)))) :
    Powers.EveryWeightedGlobal (Powers.power δ σ) (criticalWeight σ p (max 4 (2*p))) ↔ p ≤ 1 :=
  Powers.log_weight_iff_of_negative hδ hσ hlt hneg

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hneg : NegativeCase (Powers.power δ σ) (weight σ)) :
    ∃ a b T u v, SupercriticalString δ σ a b T u v ∧
      ∀ s r : ℝ, 0 < s → 0 < r →
        (Moment (String.wave u 0) (Kirchhoff.velocity (String.wave u) 0) s r ↔
         Powers.critical σ < s) :=
  exact_orders_of_negative hδ hσ hlt hneg

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {ν : Measure Y} {ω g : Y → ℝ}
  {a b : Y → E} {u v : ℝ → Y → E} {m : ℝ → ℝ}

example (hσ : σ ≤ 1/4) (hm : Measurable ω) (hn : ∀ᵐ y ∂ν, 0 ≤ ω y)
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν)
    (hw : IntegrableOn (fun y =>
      exp (weight σ (ω y)) * ω y * (‖a y‖ ^ 2 + ‖b y‖ ^ 2)) {y | 1 ≤ ω y} ν) :
    ∀ s : ℝ, Powers.critical σ < s → ∀ r : ℝ, 0 < r →
      MemLp (fun y => exp (r * ω y ^ (1/s)) • a y) 2 ν ∧
      MemLp (fun y => exp (r * ω y ^ (1/s)) • b y) 2 ν :=
  supercritical_domains hσ hm hn ha hb hw

example (hs : Local.IsSolution ν ω g m (Ici 0) 0 a b u v)
    (hm : Measurable ω) (hω : ∀ᵐ y ∂ν, 1 ≤ ω y) (hδ : 0 < δ)
    (hσ : 0 < σ) (hg : ∀ᵐ y ∂ν, g y = δ * (ω y) ^ (2 * σ))
    (hd : Decay ν ω g a b u v) (t : ℝ) (ht : 0 < t) (q : ℝ) :
    MemLp (fun y => (ω y ^ (2*q)) • u t y) 2 ν ∧
    MemLp (fun y => (ω y ^ (2*q)) • v t y) 2 ν := by
  obtain ⟨C,hC,κ,hκ,h⟩ := hd
  exact smoothing_of_decay hs hm hω hδ hσ hg hC.le hκ h ht.le ht q

#print axioms regular_damping
#print axioms log_damping_iff
#print axioms common_weight_mass
#print axioms criticalWeight_dini_iff
#print axioms Powers.integral_log_damping
#print axioms Powers.integral_log_weight
#print axioms Powers.integral_common_finite
#print axioms supercritical_domains
#print axioms common_finite_including_zero
#print axioms smoothing_of_decay
#print axioms subcritical_all
#print axioms physical_supercritical
#print axioms exact_orders_of_negative
#print axioms Powers.log_weight_global
#print axioms Powers.log_weight_iff_of_negative
#print axioms Powers.log_damping_wave
#print axioms Powers.log_damping_wave_iff_of_negative

end Damping.LogWeights.Checks

namespace Damping.LogWeights.Checks

variable {δ σ : ℝ}

example {ψ : ℝ → ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hψ : Weight ψ) :
    Waits.criterion (Powers.power δ σ) (fun x : ℝ => ψ (x^(1-2*σ))) < ⊤ ↔
      Waits.criterion (fun _ => 0) ψ < ⊤ :=
  Powers.pullback_criterion hδ hσ hlt hψ

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (β : ℝ) :
    Waits.criterion (Powers.power δ σ) (iteratedWeight σ β) < ⊤ ↔ 1 < β :=
  integral_iterated_iff hδ hσ hlt β

example (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hneg : NegativeCase (Powers.power δ σ) (iteratedWeight σ 2)) :
    ∃ a b T u v, SupercriticalString δ σ a b T u v ∧
      ∀ p r : ℝ, 0 < r →
        (Kirchhoff.Weights.InitialEnergy (criticalWeight σ p (max 4 (2*p))) r
          (String.wave u 0) (Kirchhoff.velocity (String.wave u) 0) ↔ 1 < p) := by
  obtain ⟨a,b,T,u,v,h,_,he,_⟩ := exact_log_and_gevrey_of_negative hδ hσ hlt hneg
  exact ⟨a,b,T,u,v,h,he⟩

#print axioms Powers.pullback_tail
#print axioms Powers.power_finite_iff_finiteWeight
#print axioms Powers.pullback_criterion
#print axioms critical_le_iterated
#print axioms integral_iterated_iff
#print axioms all_log_orders_of_negative
#print axioms exact_log_and_gevrey_of_negative

end Damping.LogWeights.Checks
