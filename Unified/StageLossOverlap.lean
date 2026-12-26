module

public import Damping.ArcsDamped

@[expose] public section

/-!
# The common part of two unequal stops

At a fixed old label the drag and frequency are identical on both
paths. The comparison of the velocities therefore charges only one
factor of the frequency, multiplying the model amplitude.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Arcs Set

variable {S T H U D E t ρ d e : ℝ} {c b x v y w : ℝ → ℝ}

theorem shorten (hc : Control H S c) (ht : t ∈ Icc 0 S) : Control H t c := by
  have h : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  refine ⟨hc.one,ht.1,fun u hu => hc.upper u (h hu),fun u hu => hc.lower u (h hu),?_⟩
  intro u hu
  obtain ⟨p,hp,hq⟩ := hc.slopes u (h hu)
  exact ⟨p,hp.mono h,hq⟩

theorem damped_shorten (h : Damped S ρ d c x v) (ht : t ∈ Icc 0 S) : Damped t ρ d c x v := by
  have hs : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  intro u hu
  obtain ⟨hx,hv⟩ := h u (hs hu)
  exact ⟨hx.mono hs,hv.mono hs⟩

def variation (U T : ℝ) := 1 + U + U^2*T

theorem variation_one (hU : 0 ≤ U) (hT : 0 ≤ T) : 1 ≤ variation U T :=
  (le_add_of_nonneg_right hU).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hT))

theorem overlap (hc : Control H D c) (hb : Control H E b)
    (hx : Damped D ρ d c x v) (hy : Damped E ρ d b y w) (hd : 0 ≤ d)
    (hz : amp (x 0-y 0) (v 0-w 0) ≤ e) (hρ : |ρ| * amp (y 0) (w 0) ≤ 1)
    (he : ∀ u, u ∈ Icc 0 D → u ∈ Icc 0 E → |c u-b u| ≤ e)
    (ht : t ∈ Icc 0 D) (hs : t ∈ Icc 0 E)
    (hT : t ≤ T) (hU : factor H t ≤ U) :
    |v t-w t| ≤ variation U T * e := by
  have h₀ := (amp_nonneg _ _).trans hz
  have hf := factor_nonneg hc.pos.le t
  have hu := hf.trans hU
  have ht₀ := ht.1
  have h₁ := (shorten hc ht).compare (shorten hb hs) hd hd
    (damped_shorten hx ht) (damped_shorten hy hs) h₀
    (fun u hu => he u (Icc_subset_Icc_right ht.2 hu) (Icc_subset_Icc_right hs.2 hu))
    (Set.right_mem_Icc.mpr ht.1)
  simp only [sub_self,abs_zero,zero_mul,mul_zero,add_zero] at h₁
  have h₂ : |ρ| * e * (factor H t * amp (y 0) (w 0)) * t ≤ e * U * T := by
    rw [show |ρ| * e * (factor H t * amp (y 0) (w 0)) * t =
      |ρ| * amp (y 0) (w 0) * (e * factor H t * t) by ring]
    refine (mul_le_of_le_one_left (by positivity) hρ).trans ?_
    gcongr
  have h₃ := ht₀.trans hT
  refine (le_amp_snd _ _).trans (h₁.trans ?_)
  refine (mul_le_mul_of_nonneg_left (add_le_add hz h₂) hf).trans ?_
  refine (mul_le_mul_of_nonneg_right hU (by positivity : 0 ≤ e + e*U*T)).trans ?_
  unfold variation
  linarith only [h₀]

end Kirchhoff.Unified.Stage.Loss
