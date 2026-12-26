module

public import Damping.ArcsMixed
public import Damping.ArcsActive
public import Damping.ArcsFinite

@[expose] public section

/-!
# Controlled trajectories in the maximum norm

The same estimates will be applied to the three active pairs and to
the image of any vector of norm at most one under a transfer.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Cascade.ShortArcs (drift drift_bound state_le coords_le)

variable {ι : Type*} [Fintype ι]

structure Trace (H T : ℝ) (ρ d : ι → ℝ) (c : ℝ → ℝ)
    (f : ℝ → Modal.State ι) : Prop where
  control : Control H T c
  freq : ∀ i, |ρ i| ≤ H
  damp : ∀ i, 0 ≤ d i
  drag : ∀ i, d i ≤ H
  state : ∀ u ∈ Icc 0 T, ‖f u‖ ≤ H
  track : Track T ρ d c f

def speed (H : ℝ) := (H * (1+H) + 2 * H) * H

def speedLip (H : ℝ) := H * (1+H) + (1+H+H)*H + 4*H

def speedShift (H : ℝ) := speedLip H * (1 + speed H + H)

def traceBound (H T : ℝ) := H + factor H T * H

variable {H T ε s t : ℝ} {ρ d η e : ι → ℝ} {c b : ℝ → ℝ}
  {f g : ℝ → Modal.State ι} {u v : Modal.State ι}

theorem speed_nonneg (hH : 0 ≤ H) : 0 ≤ speed H := by unfold speed; positivity
theorem speedLip_nonneg (hH : 0 ≤ H) : 0 ≤ speedLip H := by unfold speedLip; positivity
theorem speedShift_nonneg (hH : 0 ≤ H) : 0 ≤ speedShift H := by
  have hs := speed_nonneg hH
  have hl := speedLip_nonneg hH
  unfold speedShift
  positivity

theorem traceBound_ge (hH : 0 ≤ H) (T : ℝ) : H ≤ traceBound H T :=
  le_add_of_nonneg_right (mul_nonneg (factor_nonneg hH T) hH)

theorem track_components (h : Track T ρ d c f) (ht : t ∈ Icc 0 T) (i : ι) :
    HasDerivWithinAt (fun s => (f s).1 i) (ρ i * (f t).2 i) (Icc 0 T) t ∧
    HasDerivWithinAt (fun s => (f s).2 i)
      (-ρ i * c t * (f t).1 i - 2 * d i * (f t).2 i) (Icc 0 T) t := by
  have hx := hasDerivWithinAt_pi.mp (h t ht).fst i
  have hv := hasDerivWithinAt_pi.mp (h t ht).snd i
  exact ⟨hx.congr_deriv (by simp [motion,drift,friction]),
    hv.congr_deriv (by simp only [motion,drift,friction,Prod.snd_add,Pi.add_apply]; ring)⟩

theorem Trace.motion_le (h : Trace H T ρ d c f) (ht : t ∈ Icc 0 T) :
    ‖motion ρ d (c t) (f t)‖ ≤ speed H := by
  have hH := h.control.pos.le
  apply state_le (speed_nonneg hH)
  intro i
  have hP := coords_le (f t) i
  have hp := amp_le (hP.1.trans (h.state t ht)) (hP.2.trans (h.state t ht))
  have hb := damped_velocity (h.control.abs ht) hp (ρ i) (d i)
  rw [abs_of_nonneg (h.damp i)] at hb
  have hv : amp (ρ i * (f t).2 i) (-ρ i * c t * (f t).1 i - 2 * d i * (f t).2 i) ≤
      speed H := hb.trans (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (h.freq i) (by positivity))
        (mul_le_mul_of_nonneg_left (h.drag i) (by norm_num))) hH)
  constructor
  · simpa [motion, drift, friction] using (le_amp_fst _ _).trans hv
  · simpa [motion, drift, friction, sub_eq_add_neg] using (le_amp_snd _ _).trans hv


theorem Trace.continuous (h : Trace H T ρ d c f) : ContinuousOn f (Icc 0 T) :=
  fun t ht => (h.track t ht).continuousWithinAt

theorem Trace.velocity (h : Trace H T ρ d c f) :
    ContinuousOn (fun u => motion ρ d (c u) (f u)) (Icc 0 T) := by
  have h₁ (i : ι) : ContinuousOn (fun u => (f u).1 i) (Icc 0 T) :=
    (continuous_apply _).comp_continuousOn h.continuous.fst
  have h₂ (i : ι) : ContinuousOn (fun u => (f u).2 i) (Icc 0 T) :=
    (continuous_apply _).comp_continuousOn h.continuous.snd
  have hx : ContinuousOn (fun u i => ρ i * (f u).2 i + (0:ℝ)) (Icc 0 T) :=
    continuousOn_pi.mpr fun i => (continuousOn_const.mul (h₂ i)).add continuousOn_const
  have hv : ContinuousOn (fun u i => -ρ i * c u * (f u).1 i + -2 * d i * (f u).2 i)
      (Icc 0 T) :=
    continuousOn_pi.mpr fun i =>
      ((continuousOn_const.mul h.control.continuousOn).mul (h₁ i)).add
        (continuousOn_const.mul (h₂ i))
  exact hx.prodMk hv

theorem Trace.increment (h : Trace H T ρ d c f) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖f t - f s‖ ≤ speed H * |t - s| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun u => motion ρ d (c u) (f u)) h.track (fun _ hu => h.motion_le hu) hs ht

theorem friction_change (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hd : ∀ i, |d i| ≤ H) (he : ∀ i, |d i - e i| ≤ ε)
    (hv : ‖v‖ ≤ H) (huv : ‖u-v‖ ≤ ε) :
    ‖friction d u - friction e v‖ ≤ 4*H*ε := by
  have ha := friction_bound hd hH huv
  have hb := friction_bound (d := fun i => d i - e i) he hε hv
  have heq : friction d u - friction e v =
      friction d (u-v) + friction (fun i => d i - e i) v := by
    apply Prod.ext
    · simp [friction]
    · funext i
      simp only [friction,Prod.snd_add,Prod.snd_sub,Pi.add_apply,Pi.sub_apply]
      ring
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))


theorem Trace.motion_diff (h : Trace H T ρ d c f) (h' : Trace H T η e b g)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (hρ : ∀ i, |ρ i - η i| ≤ ε) (hd : ∀ i, |d i - e i| ≤ ε)
    (hc : |c t - b s| ≤ ε) (hf : ‖f t - g s‖ ≤ ε) :
    ‖motion ρ d (c t) (f t) - motion η e (b s) (g s)‖ ≤ speedLip H * ε := by
  have hH := h.control.pos.le
  have hε := (norm_nonneg _).trans hf
  have ha := drift_bound (z := f t) (w := g s) hH (le_refl 0) hε h.freq hρ
    (h.control.abs ht) (h'.control.abs hs) (by simpa using hc) (h'.state s hs)
  have hb := friction_change hH hε
    (fun i => (abs_of_nonneg (h.damp i)).trans_le (h.drag i)) hd (h'.state s hs) hf
  rw [motion,motion,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  unfold speedLip
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ H * (1+H) by positivity)]

theorem Trace.shifted (h : Trace H T ρ d c f) (h' : Trace H T η e b g)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (hρ : ∀ i, |ρ i - η i| ≤ ε) (hd : ∀ i, |d i - e i| ≤ ε)
    (hc : |c t - b t| ≤ ε) (hf : ‖f t - g t‖ ≤ ε) (hδ : |t-s| ≤ ε) :
    ‖motion ρ d (c t) (f t) - motion η e (b s) (g s)‖ ≤ speedShift H * ε := by
  have hH := h.control.pos.le
  have hε := (norm_nonneg _).trans hf
  have hv := speed_nonneg hH
  have hi : ε ≤ (1 + speed H + H) * ε :=
    le_mul_of_one_le_left hε ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hH))
  rw [speedShift, mul_assoc]
  refine h.motion_diff h' ht hs (fun i => (hρ i).trans hi) (fun i => (hd i).trans hi) ?_ ?_
  · refine (abs_sub_le _ (b t) _).trans ((add_le_add hc (h'.control.increment ht hs)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hδ hH, mul_nonneg hv hε]
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (g t) _).trans
      ((add_le_add hf (h'.increment ht hs)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hδ hv, mul_nonneg hH hε]

end Damping.Arcs
