module

public import Damping.ArcsDriven
public import Kirchhoff.Gevrey.EventDiffWindow

@[expose] public section

/-!
# Restricting the transverse comparison to a closed time window

Extend a continuous velocity by clipping the time. Its primitive
continues the original curve with its endpoint velocities. The extended
curve is used only to invoke the fixed-window comparison theorem.
-/

noncomputable section

namespace Damping.Arcs

open Set MeasureTheory
open Kirchhoff.Gevrey.EventDiff (sync_stopped timeFactor timeError outputError)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {f g F G df dF dG : ℝ → V} {T a b s t S U m K ε δ D : ℝ}

def clip (T : ℝ) (v : ℝ → V) (x : ℝ) := v (max 0 (min x T))

def prolong (T : ℝ) (f df : ℝ → V) (x : ℝ) :=
  f 0 + ∫ u in (0:ℝ)..x, clip T df u

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] in
theorem clip_eq (v : ℝ → V) (ht : t ∈ Icc 0 T) : clip T v t = v t := by
  simp [clip,min_eq_left ht.2,max_eq_right ht.1]

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem clip_continuous (hT : 0 ≤ T) (hc : ContinuousOn df (Icc 0 T)) :
    Continuous (clip T df) := by
  refine hc.comp_continuous (f := fun u => max 0 (min u T)) (by fun_prop) ?_
  exact fun u => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem prolong_deriv (f : ℝ → V) (hT : 0 ≤ T) (hc : ContinuousOn df (Icc 0 T))
    (x : ℝ) : HasDerivAt (prolong T f df) (clip T df x) x := by
  have hv := clip_continuous hT hc
  exact (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 x)
    hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add (f 0)

theorem prolong_eq (hd : ∀ x ∈ Icc 0 T, HasDerivWithinAt f (df x) (Icc 0 T) x)
    (hc : ContinuousOn df (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    prolong T f df t = f t := by
  let z := fun u => prolong T f df u - f u
  have hz (u) (hu : u ∈ Icc 0 T) : HasDerivWithinAt z 0 (Icc 0 T) u := by
    have hp := prolong_deriv f (ht.1.trans ht.2) hc u
    rw [clip_eq df hu] at hp
    exact (hp.hasDerivWithinAt.sub (hd u hu)).congr_deriv (sub_self _)
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : V)) (C := 0) hz (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  have h₀ : z 0 = 0 := by simp [z,prolong]
  rw [h₀,sub_zero,zero_mul,norm_le_zero_iff] at hh
  exact sub_eq_zero.mp hh


/-- Changes of the stopping time and of the stopped output, for a
section functional on a product space as well as on the active state. -/
theorem mixed_stop {ℓ : V →L[ℝ] ℝ} (hℓ : ∀ z, |ℓ z| ≤ ‖z‖)
    (hm : 0 < m) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hS : S ∈ Icc 0 T) (hU : U ∈ Icc 0 T)
    (hW : Icc a b ⊆ Icc (0:ℝ) T) (hSl : S ∈ Icc a b) (hUl : U ∈ Icc a b)
    (hfz : ℓ (f s) = 0) (hgz : ℓ (g t) = 0)
    (hFz : ℓ (F S) = 0) (hGz : ℓ (G U) = 0)
    (hf : ∀ u ∈ Icc 0 T, HasDerivWithinAt f (df u) (Icc 0 T) u)
    (hF : ∀ u ∈ Icc 0 T, HasDerivWithinAt F (dF u) (Icc 0 T) u)
    (hG : ∀ u ∈ Icc 0 T, HasDerivWithinAt G (dG u) (Icc 0 T) u)
    (hcf : ContinuousOn df (Icc 0 T)) (hcF : ContinuousOn dF (Icc 0 T))
    (hcG : ContinuousOn dG (Icc 0 T))
    (hv : ∀ u ∈ Icc a b, m ≤ ℓ (dF u))
    (hb : ∀ u ∈ Icc 0 T, ‖dF u‖ ≤ K)
    (hd : ∀ u ∈ Icc 0 T, ‖dF u - dG u‖ ≤ K * D)
    (hc : ‖f t - g t‖ ≤ K * D)
    (he : ‖f t - g t - (F t - G t)‖ ≤ ε * D)
    (hδ : δ ≤ ε) (hε : ε ≤ m/2) (hsS : |s-S| ≤ δ) (htU : |t-U| ≤ δ)
    (hvel : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |x-y| ≤ δ → ‖df x - dF y‖ ≤ ε) :
    |s - t| ≤ timeFactor K m * D ∧
    |s - t - (S - U)| ≤ timeError K m * ε * D ∧
    ‖(f s - g t) - (F S - G U)‖ ≤ outputError K m * ε * D := by
  have hT := hs.1.trans hs.2
  have hfs := prolong_eq hf hcf hs
  have hft := prolong_eq hf hcf ht
  have hFS := prolong_eq hF hcF hS
  have hGU := prolong_eq hG hcG hU
  have hFt := prolong_eq hF hcF ht
  have hGt := prolong_eq hG hcG ht
  have hh := sync_stopped (f := prolong T f df) (F := prolong T F dF) (G := prolong T G dG)
    (df := clip T df) (dF := clip T dF) (dG := clip T dG) hℓ hm hK hD
    hs ht hS hU hSl hUl (by rwa [hfs]) hgz (by rwa [hFS]) (by rwa [hGU])
    (prolong_deriv _ hT hcf) (prolong_deriv _ hT hcF) (prolong_deriv _ hT hcG)
    (fun u hu => by rw [clip_eq dF (hW hu)]; exact hv u hu)
    (fun u hu => by rw [clip_eq dF hu]; exact hb u hu)
    (fun u hu => by rw [clip_eq dF hu, clip_eq dG hu]; exact hd u hu)
    (by rwa [hft]) (by rwa [hft,hFt,hGt]) hδ hε hsS htU
    (fun x hx y hy => by rw [clip_eq df hx, clip_eq dF hy]; exact hvel x hx y hy)
  rwa [hfs, hFS, hGU] at hh

end Damping.Arcs
