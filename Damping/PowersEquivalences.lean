module

public import Damping.PowersSharp
public import Damping.PowersWave
public import Damping.LogWeightsPhysical

@[expose] public section

/-!
# Equivalences for the string

The positive regularity assertion concerns the physical solution with
its actual derivatives. A solution on the finite side determines an
exact boundary for the joint exponential norm of its two traces.
-/

noncomputable section

open Set Real MeasureTheory

namespace Damping.Powers

variable {γ : ℝ → ℝ} {δ σ s : ℝ}

def EveryGevreyWave (γ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, a 0 = 0 → b 0 = 0 →
    String.Gevrey s a → String.Gevrey s b →
      ∃ u v, String.GlobalWave γ a b u v

theorem gevrey_wave_iff_global {G : ℝ} (hs : 0 < s)
    (hγ : ∀ n : ℕ, 0 ≤ γ n) (hG : 0 ≤ G) (hg : ∀ n : ℕ, γ n ≤ G * (1+(n:ℝ))) :
    EveryGevreyWave γ s ↔ EveryGevreyGlobal γ s := by
  constructor
  · intro h a b ha0 hb0 ha hb
    obtain ⟨u,v,hsol⟩ := h a b ha0 hb0 ha hb
    exact ⟨u,v,hsol.1⟩
  · intro h a b ha0 hb0 ha hb
    obtain ⟨u,v,hsol⟩ := h a b ha0 hb0 ha hb
    exact ⟨u,v,hsol.global_wave hγ hG hg (Friction.smooth_of_gevrey hs ha)
      (Friction.smooth_of_gevrey hs hb)⟩

theorem power_gevrey_wave_iff_global (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ ≤ 1/2)
    (hs : 0 < s) :
    EveryGevreyWave (power δ σ) s ↔ EveryGevreyGlobal (power δ σ) s :=
  gevrey_wave_iff_global hs (fun n => power_nonneg hδ.le σ (Nat.cast_nonneg n)) hδ.le
    (fun n => power_growth hδ.le hσ hlt (Nat.cast_nonneg n))

theorem weighted_implies_smooth (h : EveryWeightedGlobal γ (fun _ => 0)) :
    EverySmoothGlobal γ := by
  intro a b ha0 hb0 ha hb
  have hd := smooth_graph ha hb
  refine h a b ha0 hb0 hd ⟨1, one_pos, ?_⟩
  simpa only [HasData, mul_zero] using zero_data
    (measurable_of_countable _).aemeasurable
    (Filter.Eventually.of_forall Nat.cast_nonneg) hd

theorem smooth_implies_gevrey (hs : 0 < s) (h : EverySmoothGlobal γ) :
    EveryGevreyGlobal γ s :=
  fun a b ha0 hb0 ha hb => h a b ha0 hb0
    (Friction.smooth_of_gevrey hs ha) (Friction.smooth_of_gevrey hs hb)

end Damping.Powers

namespace Damping.LogWeights

open Kirchhoff

variable {δ σ s r T : ℝ} {a b : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}

/-- At a fixed radius the moment is finite exactly above the critical
order, assuming the universal global assertion up to that order. -/
theorem SupercriticalString.moment_iff_of_global
    (hex : SupercriticalString δ σ a b T u v)
    (hδ : 0 < δ) (hs : 0 < s) (hr : 0 < r)
    (hglob : 0 < s → s ≤ Powers.critical σ → Powers.EveryGevreyGlobal (Powers.power δ σ) s) :
    Moment (String.wave u 0) (velocity (String.wave u) 0) s r ↔ Powers.critical σ < s := by
  obtain ⟨_,hsol,hb,_,hc,_,hm,_⟩ := hex
  refine ⟨fun h => ?_, fun h => hm s h r hr⟩
  by_contra! hsc
  have hpair := h.gevrey hr hc
  exact Powers.not_every_gevrey_global
    (fun n => Powers.power_nonneg hδ.le σ (Nat.cast_nonneg n))
    hpair.1 hpair.2 hsol hb (hglob hs hsc)

end Damping.LogWeights

