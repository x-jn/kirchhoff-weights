module

public import Damping.PowersNecessity
public import Damping.LogWeightsString
public import Damping.Friction
public import Damping.WaitsCriterion

@[expose] public section

/-!
# Necessary conditions for universal solvability on the string

All three classes use the same notion of solution. In the negative
direction a single example is enough to exclude a universal assertion.
No global existence theorem is invoked in these exclusions.
-/

noncomputable section

open Set MeasureTheory Real

namespace Damping.Powers

variable {γ φ : ℝ → ℝ} {δ σ s p : ℝ}

/-- The graph condition includes all frequencies. The exponential
moment, with a single positive radius, is only on the high spectrum. -/
def EveryWeightedGlobal (γ φ : ℝ → ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, a 0 = 0 → b 0 = 0 →
    Local.InDomain Measure.count (fun n : ℕ => (n : ℝ)) a b →
    (∃ r > (0 : ℝ), HasData Measure.count (fun n : ℕ => (n : ℝ))
      (fun x => r * φ x) a b) →
    ∃ u v, String.Solves γ (Ici 0) a b u v

def EveryGevreyGlobal (γ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, a 0 = 0 → b 0 = 0 →
    String.Gevrey s a → String.Gevrey s b →
      ∃ u v, String.Solves γ (Ici 0) a b u v

theorem string_gevrey {a : ℕ → ℝ} (ha : String.Gevrey s a) :
    Gevrey Measure.count (fun n : ℕ => (n : ℝ)) s a := by
  obtain ⟨r,hr,h⟩ := ha
  refine (gevrey_iff (measurable_of_countable _)).mpr
    ⟨(measurable_of_countable _).aestronglyMeasurable, r, hr, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  exact integrable_count_iff.mpr h.norm

theorem not_every_weighted_global (hγ : ∀ n : ℕ, 0 ≤ γ n) (hφ : Weight φ)
    (hex : String.Counterexample γ φ) : ¬ EveryWeightedGlobal γ φ := by
  obtain ⟨a,b,T,u,v,hw,hs,_,hlim⟩ := hex
  have hd := hw.implications hφ
  intro h
  exact Friction.no_extension hγ hs hlim ordConnected_Ici hlim.1.le
    (h a b hs.1 hs.2.1 hd.1 ⟨1, one_pos, hd.2 1 one_pos⟩)

theorem not_every_smooth_global {a b : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {T : ℝ}
    (hγ : ∀ n : ℕ, 0 ≤ γ n) (ha : String.SmoothData a) (hb : String.SmoothData b)
    (hs : String.Solves γ (Ico 0 T) a b u v) (hlim : String.Blowup T u v) :
    ¬ EverySmoothGlobal γ :=
  fun h => Friction.no_extension hγ hs hlim ordConnected_Ici hlim.1.le
    (h a b hs.1 hs.2.1 ha hb)

theorem not_every_gevrey_global {a b : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {T : ℝ}
    (hγ : ∀ n : ℕ, 0 ≤ γ n) (ha : String.Gevrey s a) (hb : String.Gevrey s b)
    (hs : String.Solves γ (Ico 0 T) a b u v) (hlim : String.Blowup T u v) :
    ¬ EveryGevreyGlobal γ s :=
  fun h => Friction.no_extension hγ hs hlim ordConnected_Ici hlim.1.le
    (h a b hs.1 hs.2.1 ha hb)

theorem smooth_necessary (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (hneg : σ < 1/4 → NegativeCase (power δ σ) (LogWeights.weight σ))
    (h : EverySmoothGlobal (power δ σ)) : 1/4 ≤ σ := by
  by_contra! hlt
  obtain ⟨a,b,T,u,v,ha,hb,_,hs,_,hlim⟩ :=
    LogWeights.subcritical_all hδ hσ hlt (hneg hlt)
  exact not_every_smooth_global (fun n => power_nonneg hδ.le σ (Nat.cast_nonneg n))
    ha hb hs hlim h

theorem log_smooth_necessary
    (hneg : 1/2 < p → NegativeCase (LogWeights.damping p) (fun _ => 0))
    (h : EverySmoothGlobal (LogWeights.damping p)) : p ≤ 1/2 := by
  by_contra! hlt
  obtain ⟨a,b,T,u,v,ha,hb,hs,_,hlim⟩ :=
    LogWeights.log_damping_of_dichotomy hlt (hneg hlt)
  exact not_every_smooth_global (fun n => (LogWeights.damping_pos p n).le) ha hb hs hlim h

theorem gevrey_necessary (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hneg : critical σ < s → NegativeCase (power δ σ) (LogWeights.weight σ))
    (h : EveryGevreyGlobal (power δ σ) s) : s ≤ critical σ := by
  by_contra! hgt
  obtain ⟨a,b,T,u,v,_,_,hgev,hsol,_,hlim⟩ :=
    LogWeights.subcritical_of_dichotomy hδ hσ hlt (hneg hgt)
  exact not_every_gevrey_global (fun n => power_nonneg hδ.le σ (Nat.cast_nonneg n))
    (hgev s hgt).1 (hgev s hgt).2 hsol hlim h

theorem weighted_necessary (hγ : RegularDamping γ) (hφ : Weight φ)
    (hneg : NegativeCase γ φ) (h : EveryWeightedGlobal γ φ) :
    Waits.criterion γ φ = ⊤ := by
  apply (Waits.infinite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mp
  intro hc
  exact not_every_weighted_global (fun n => hγ.2.1 n (Nat.cast_nonneg n)) hφ
    (hneg hγ hφ hc) h

end Damping.Powers
