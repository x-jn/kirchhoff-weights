module

public import Damping.ArcsDamped
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# A signed oscillator throughout one slow period

The second coordinate of a parameter in the spectral ball may
be negative even if the physical damping is nonnegative. A direct
bound on the vector field therefore precedes the estimate of the
loss on the support of the measure.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Set Damping.Arcs

variable {H T ρ d s t : ℝ} {c x v : ℝ → ℝ}

def gain (H : ℝ) := Real.exp ((H+3)*H)

theorem gain_pos (H : ℝ) : 0 < gain H := Real.exp_pos _

theorem gain_le (hH : Real.exp 1 ≤ H) : gain H ≤ factor H H := by
  have hh : 5/2 ≤ H := by linarith only [Real.exp_one_gt_d9,hH]
  have hm : 0 ≤ H := by linarith
  have ha : H+3 ≤ H^2 := by
    linarith only [hh,mul_le_mul_of_nonneg_right hh hm,sq H]
  have hb : 1 ≤ 2*H*(H+1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hm)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le hb)

theorem signed_bound (hc : Control H T c) (hT : T ≤ H)
    (hρ : |ρ| ≤ 1) (hd : |d| ≤ 1)
    (h : Damped T ρ d c x v) (ht : t ∈ Icc 0 T) :
    amp (x t) (v t) ≤ gain H * amp (x 0) (v 0) := by
  have hm := hc.pos.le
  have hu : |ρ| * (1+H) + 2 * |d| ≤ H+3 := by
    linarith only [mul_le_of_le_one_left (show 0 ≤ 1+H by positivity) hρ,hd]
  let z := fun u => (x u,v u)
  let dz := fun u => (ρ*v u,-ρ*c u*x u-2*d*v u)
  have hh (u) (h₀ : u ∈ Icc 0 T) : HasDerivWithinAt z (dz u) (Icc 0 T) u :=
    (h u h₀).1.prodMk (h u h₀).2
  have hh' : ‖z t‖ ≤ ‖z 0‖ * Real.exp ((H+3)*(t-0)) := by
    rw [← gronwallBound_ε0]
    refine norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := dz)
      (fun _ h₀ => (hh _ h₀).continuousWithinAt) ?_ le_rfl ?_ _ ht
    · intro u h₀
      exact (hh u (Ico_subset_Icc_self h₀)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE h₀.2) (Icc_subset_Icc_left h₀.1))
    · intro u h₀
      rw [add_zero]
      exact (damped_velocity (hc.abs (Ico_subset_Icc_self h₀))
        (le_refl (amp (x u) (v u))) ρ d).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  rw [sub_zero,mul_comm] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (ht.2.trans hT) (by positivity))) (norm_nonneg _))

theorem signed_increment (hc : Control H T c) (hT : T ≤ H)
    (hρ : |ρ| ≤ 1) (hd : |d| ≤ 1)
    (h : Damped T ρ d c x v) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    amp (x t - x s) (v t - v s) ≤
      (|ρ| * (1+H) + 2 * |d|) * (gain H * amp (x 0) (v 0)) * |t - s| := by
  have hvel (u) (hu : u ∈ Icc 0 T) :=
    damped_velocity (hc.abs hu) (signed_bound hc hT hρ hd h hu) ρ d
  apply amp_le
  · refine Damping.Arcs.increment (convex_Icc _ _) ?_ ht hs
    intro u hu
    exact ⟨_, (h u hu).1, (le_amp_fst _ _).trans (hvel u hu)⟩
  · refine Damping.Arcs.increment (convex_Icc _ _) ?_ ht hs
    intro u hu
    exact ⟨_, (h u hu).2, (le_amp_snd _ _).trans (hvel u hu)⟩

end Kirchhoff.Unified.Forecast.Packet
