module

public import Unified.ForecastPhysical
public import Unified.ForecastPath

@[expose] public section

/-!
# The target mark in the source clock

Both periodic families are read in one time unit. The speed change
at the target is exactly one or a, depending on the generation.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Damping.Arcs Damping.Waits Set Weights.Old Gevrey.Averaging

variable {ι : Type*} {C χ D a R : ℝ} {p : Orbit ι}

theorem maps_period (hχ : 0 < χ) (T : ℝ) :
    MapsTo (fun t => χ*t) (Icc 0 (T/χ)) (Icc 0 T) := by
  intro t ht
  exact ⟨mul_nonneg hχ.le ht.1,(mul_comm χ t).trans_le ((le_div_iff₀ hχ).mp ht.2)⟩

theorem Orbit.Regular.readAt (h : p.Regular C) (hχ : Admissible C χ) (hD : C^2 ≤ D) :
    (p.readAt χ).Regular D := by
  have hC := h.control.one
  have hχ' := hχ.pos hC
  have hd := (le_self_pow₀ hC (by decide : (2:ℕ) ≠ 0)).trans hD
  have hc := h.control.enlarge hd
  have hm := maps_period hχ' p.duration
  have ht := (Reference.regular_readAt h.valid hC hχ hD).1
  refine ⟨ht, h.cont.comp (continuous_const.mul continuous_id), ?_, ?_, ?_⟩
  · refine ⟨hc.one,div_nonneg hc.time hχ'.le,
      fun _ hn => hc.upper _ (hm hn),fun _ hn => hc.lower _ (hm hn),?_⟩
    intro t hn
    obtain ⟨d,hd',hb⟩ := h.control.slopes _ (hm hn)
    refine ⟨d * (χ * 1),hd'.comp t ((hasDerivAt_id' t).const_mul χ).hasDerivWithinAt hm,?_⟩
    rw [mul_one,abs_mul,abs_of_pos hχ']
    exact (mul_le_mul hb hχ.2 hχ'.le h.control.pos.le).trans ((pow_two _).symm.le.trans hD)
  · exact fun i hi => (h.velocity i hi).comp (continuous_const.mul continuous_id).continuousOn hm
  · exact fun _ hn => (h.kinetic _ (hm hn)).trans hd

def speed (a : ℝ) (M m : ℕ) := a ^ (m/4 - M/4)

theorem speed_source (a : ℝ) (M : ℕ) : speed a M M = 1 := by simp [speed]

theorem speed_target (a : ℝ) (M : ℕ) :
    speed a M (M+1) = if M % 4 = 3 then a else 1 := by
  unfold speed
  split
  · rw [show (M+1)/4 - M/4 = 1 by omega, pow_one]
  · rw [show (M+1)/4 - M/4 = 0 by omega, pow_zero]

theorem speed_bound (hC : a ≤ C) (ha : 1 < a) {m M : ℕ} (hm : m = M ∨ m = M+1) :
    Admissible C (speed a M m) := by
  have hc := ha.le.trans hC
  have hl := inv_le_one_of_one_le₀ hc
  rcases hm with rfl | rfl
  · rw [speed_source]
    exact ⟨hl,hc⟩
  · rw [speed_target]
    split
    · exact ⟨hl.trans ha.le,hC⟩
    · exact ⟨hl,hc⟩

def inClock (a : ℝ) (M m : ℕ) (P : Parameter → Orbit ι) (x : Parameter) :=
  (P x).readAt (speed a M m)

theorem inClock_time (a R : ℝ) {M m : ℕ} (hm : M ≤ m) (P : Parameter → Orbit ι)
    (x : Parameter) :
    (inClock a M m P x).duration / freq R a (M/4) = (P x).duration / freq R a (m/4) := by
  rw [inClock,Orbit.period_time,speed,← freq_add,Nat.add_sub_of_le (Nat.div_le_div_right hm)]

end Kirchhoff.Unified.Forecast
