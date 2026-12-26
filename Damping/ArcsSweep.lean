module

public import Damping.ArcsTrace
public import Damping.ArcsJet

@[expose] public section

/-!
# Mixed differences evaluated at four different stops

The section projection acts on the active coordinates. The same
functional can be used after adjoining observed coordinates in the
maximum product norm. Thus stopped transfer columns and the active
output can share the time estimate.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Gevrey.EventDiff (timeFactor timeError outputError)

def stopSize (H : ℝ) := 1 + speed H + speedLip H
def stopTol (H T : ℝ) := 1 + mixGain H T + speedShift H
def stopCost (H T m : ℝ) := outputError (stopSize H) m * stopTol H T

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H T ε P m s t S U a b : ℝ}
    {f g F G df dF dG : ℝ → V} {y z Y Z dy dY dZ : ℝ → W}

/-- Bounds at a common time, with derivative control on the first
trajectory and the two ideal trajectories. -/
structure Sweep (H T ε P : ℝ) (f g F G df dF dG : ℝ → V) : Prop where
  actual : ∀ u ∈ Icc 0 T, HasDerivWithinAt f (df u) (Icc 0 T) u
  ideal : ∀ u ∈ Icc 0 T, HasDerivWithinAt F (dF u) (Icc 0 T) u
  ideal' : ∀ u ∈ Icc 0 T, HasDerivWithinAt G (dG u) (Icc 0 T) u
  cont : ContinuousOn df (Icc 0 T)
  contI : ContinuousOn dF (Icc 0 T)
  contI' : ContinuousOn dG (Icc 0 T)
  size : ∀ u ∈ Icc 0 T, ‖dF u‖ ≤ speed H
  deriv : ∀ u ∈ Icc 0 T, ‖dF u - dG u‖ ≤ speedLip H * P
  gap : ∀ u ∈ Icc 0 T, ‖f u - g u‖ ≤ P
  mixed : ∀ u ∈ Icc 0 T, ‖f u - g u - (F u - G u)‖ ≤ mixGain H T * (ε*P)
  moving : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, |u-v| ≤ ε → ‖df u - dF v‖ ≤ speedShift H * ε

theorem Sweep.prod (h : Sweep H T ε P f g F G df dF dG)
    (k : Sweep H T ε P y z Y Z dy dY dZ) :
    Sweep H T ε P (fun u => (f u, y u)) (fun u => (g u, z u))
      (fun u => (F u, Y u)) (fun u => (G u, Z u))
      (fun u => (df u, dy u)) (fun u => (dF u, dY u)) (fun u => (dG u, dZ u)) := by
  refine ⟨fun u hu => (h.actual u hu).prodMk (k.actual u hu),
    fun u hu => (h.ideal u hu).prodMk (k.ideal u hu),
    fun u hu => (h.ideal' u hu).prodMk (k.ideal' u hu),
    h.cont.prodMk k.cont, h.contI.prodMk k.contI, h.contI'.prodMk k.contI',
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [Prod.norm_def]
    exact max_le (h.size u hu) (k.size u hu)
  · intro u hu
    rw [Prod.norm_def]
    exact max_le (h.deriv u hu) (k.deriv u hu)
  · intro u hu
    rw [Prod.norm_def]
    exact max_le (h.gap u hu) (k.gap u hu)
  · intro u hu
    rw [Prod.norm_def]
    exact max_le (h.mixed u hu) (k.mixed u hu)
  · intro u hu v hv he
    rw [Prod.norm_def]
    exact max_le (h.moving u hu v hv he) (k.moving u hu v hv he)

theorem stopSize_ge (hH : 0 ≤ H) : 1 ≤ stopSize H :=
  (le_add_of_nonneg_right (speed_nonneg hH)).trans
    (le_add_of_nonneg_right (speedLip_nonneg hH))

theorem stopTol_ge (hH : 0 ≤ H) (T : ℝ) : 1 ≤ stopTol H T :=
  (le_add_of_nonneg_right (show 0 ≤ mixGain H T from abs_nonneg _)).trans
    (le_add_of_nonneg_right (speedShift_nonneg hH))


theorem Sweep.stop [CompleteSpace V] (h : Sweep H T ε P f g F G df dF dG)
    {ℓ : V →L[ℝ] ℝ} (hℓ : ∀ z, |ℓ z| ≤ ‖z‖)
    (hH : 0 ≤ H) (hm : 0 < m) (hP : 0 ≤ P)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hS : S ∈ Icc 0 T) (hU : U ∈ Icc 0 T)
    (hW : Icc a b ⊆ Icc (0:ℝ) T) (hSl : S ∈ Icc a b) (hUl : U ∈ Icc a b)
    (hfz : ℓ (f s) = 0) (hgz : ℓ (g t) = 0) (hFz : ℓ (F S) = 0) (hGz : ℓ (G U) = 0)
    (hv : ∀ u ∈ Icc a b, m ≤ ℓ (dF u))
    (hε : stopTol H T * ε ≤ m/2) (hsS : |s-S| ≤ ε) (htU : |t-U| ≤ ε) :
    |s - t| ≤ timeFactor (stopSize H) m * P ∧
    |s - t - (S - U)| ≤ timeError (stopSize H) m * (stopTol H T * ε) * P ∧
    ‖(f s - g t) - (F S - G U)‖ ≤ stopCost H T m * ε * P := by
  have hε₀ := (abs_nonneg _).trans hsS
  have hK := stopSize_ge hH
  have hL := speedLip_nonneg hH
  have hV := speed_nonneg hH
  have hS₀ := speedShift_nonneg hH
  have hM : 0 ≤ mixGain H T := abs_nonneg _
  have htol := stopTol_ge hH T
  have hb (u) (hu : u ∈ Icc 0 T) : ‖dF u‖ ≤ stopSize H :=
    (h.size u hu).trans ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hL))
  have hd (u) (hu : u ∈ Icc 0 T) : ‖dF u - dG u‖ ≤ stopSize H * P :=
    (h.deriv u hu).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg zero_le_one hV)) hP)
  have hc := (h.gap t ht).trans (le_mul_of_one_le_left hP hK)
  have he : ‖f t - g t - (F t - G t)‖ ≤ stopTol H T * ε * P := by
    rw [mul_assoc]
    exact (h.mixed t ht).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hS₀))
      (mul_nonneg hε₀ hP))
  have hvel (x) (hx : x ∈ Icc 0 T) (y) (hy : y ∈ Icc 0 T) (hxy : |x-y| ≤ ε) :
      ‖df x - dF y‖ ≤ stopTol H T * ε :=
    (h.moving x hx y hy hxy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg zero_le_one hM)) hε₀)
  have hh := mixed_stop hℓ hm (zero_le_one.trans hK) hP hs ht hS hU hW hSl hUl
    hfz hgz hFz hGz h.actual h.ideal h.ideal' h.cont h.contI h.contI' hv hb hd hc he
    (le_mul_of_one_le_left hε₀ htol) hε hsS htU hvel
  exact ⟨hh.1, hh.2.1, hh.2.2.trans_eq (by unfold stopCost; ring)⟩


section Trace

variable {ι : Type*} [Fintype ι] {ρ d η : ι → ℝ} {c₁ c₂ b₁ b₂ : ℝ → ℝ}
  {f₁ f₂ g₁ g₂ : ℝ → Modal.State ι}

def velocity (ρ d : ι → ℝ) (c : ℝ → ℝ) (f : ℝ → Modal.State ι) (u : ℝ) :=
  motion ρ d (c u) (f u)

theorem Four.sweep (h : Four H T ε P ρ d η c₁ c₂ b₁ b₂ f₁ f₂ g₁ g₂)
    (ha : Trace H T ρ d c₁ f₁) (hi : Trace H T η 0 b₁ g₁) (hi' : Trace H T η 0 b₂ g₂)
    (hC : ∀ u ∈ Icc 0 T, |c₁ u - b₁ u| ≤ ε)
    (he : ∀ u ∈ Icc 0 T, ‖f₁ u - g₁ u‖ ≤ ε)
    (hmix : ∀ u ∈ Icc 0 T, ‖f₁ u - f₂ u - (g₁ u - g₂ u)‖ ≤ mixGain H T * (ε*P)) :
    Sweep H T ε P f₁ f₂ g₁ g₂ (velocity ρ d c₁ f₁) (velocity η 0 b₁ g₁)
      (velocity η 0 b₂ g₂) := by
  refine ⟨h.first, h.firstIdeal, h.secondIdeal, ha.velocity, hi.velocity, hi'.velocity,
    (fun _ ht => hi.motion_le ht), ?_, h.actual_gap, hmix, ?_⟩
  · intro u hu
    exact hi.motion_diff hi' hu hu (fun _ => by simpa using h.change)
      (fun _ => by simpa using h.change) (h.ideal_change u hu) (h.ideal_gap u hu)
  · intro u hu v hv huv
    exact ha.shifted hi hu hv h.freq_change (by simpa using h.drag)
      (hC u hu) (he u hu) huv

end Trace

end Damping.Arcs
