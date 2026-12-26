module

public import Damping.ArcsDriven
public import Kirchhoff.Gevrey.ArcStabilityBounds

@[expose] public section

/-!
# Mixed differences for the damped active system

A mixed comparison uses two actual trajectories with the same damping
and two ideal trajectories without damping. The additional term after
subtraction is exactly the drag applied to the difference of the actual
velocities. The argument also works on transfer columns, for which the
coefficient comparison is supplied by the active system.
-/

noncomputable section

namespace Damping.Arcs

open Set Filter Kirchhoff
open Kirchhoff.Cascade.ShortArcs (drift coords_le state_le gronwall_factor)
open Kirchhoff.Gevrey.ArcStability (drift_mixed coeff_mixed slope slope_nonneg
  remainder remainder_pos)

variable {ι : Type*} [Fintype ι]

def friction (d : ι → ℝ) (u : Modal.State ι) : Modal.State ι :=
  (0, fun i => -2 * d i * u.2 i)

def motion (ρ d : ι → ℝ) (c : ℝ) (u : Modal.State ι) :=
  drift ρ c u + friction d u

def mixGain (H T : ℝ) := |gronwallBound 1 (slope H) (remainder H + 2) T|
def mixSpeed (H T : ℝ) := slope H * mixGain H T + (remainder H + 2)

/-- A common window suffices for the relative time derivatives. -/
def Track (T : ℝ) (ρ d : ι → ℝ) (c : ℝ → ℝ) (f : ℝ → Modal.State ι) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt f (motion ρ d (c t) (f t)) (Icc 0 T) t

variable {H T ε P t : ℝ} {ρ η d : ι → ℝ} {a b c q : ℝ → ℝ}
  {u v w z : Modal.State ι} {f g y j : ℝ → Modal.State ι}

omit [Fintype ι] in
theorem friction_sub (d : ι → ℝ) (u v : Modal.State ι) :
    friction d u - friction d v = friction d (u-v) := by
  apply Prod.ext
  · simp [friction]
  · funext i
    simp [friction, mul_sub]

theorem friction_bound (hd : ∀ i, |d i| ≤ ε) (hε : 0 ≤ ε) (hu : ‖u‖ ≤ P) :
    ‖friction d u‖ ≤ 2 * ε * P := by
  have hP := (norm_nonneg _).trans hu
  apply state_le (by positivity)
  intro i
  constructor
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · change |-2 * d i * u.2 i| ≤ _
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hd i) (by norm_num))
      ((coords_le u i).2.trans hu) (abs_nonneg _) (by positivity)

omit [Fintype ι] in
@[simp] theorem motion_zero (ρ : ι → ℝ) (a : ℝ) (u : Modal.State ι) :
    motion ρ 0 a u = drift ρ a u := by
  have hf : friction 0 u = 0 := by
    apply Prod.ext
    · rfl
    · funext i
      simp [friction]
  rw [motion, hf, add_zero]

theorem motion_mixed {A B C D : ℝ}
    (hρ : ∀ i, |ρ i| ≤ H) (hρη : ∀ i, |ρ i - η i| ≤ ε) (hd : ∀ i, |d i| ≤ ε)
    (ha : |A| ≤ H) (hc : |C| ≤ H) (hac : |A-C| ≤ (6 * H + 1) * ε)
    (hab : |A-B| ≤ P) (hcd : |C-D| ≤ P)
    (hm : |A-B-(C-D)| ≤ 6*H*‖u-v-(w-z)‖ + 7*ε*P)
    (hz : ‖z‖ ≤ H) (hvz : ‖v-z‖ ≤ ε) (hwz : ‖w-z‖ ≤ P) (huv : ‖u-v‖ ≤ P) :
    ‖motion ρ d A u - motion ρ d B v - (motion η 0 C w - motion η 0 D z)‖ ≤
      slope H * ‖u-v-(w-z)‖ + (remainder H + 2) * (ε*P) := by
  have hh := drift_mixed hρ hρη ha hc hac hab hcd hm hz hvz hwz
  have hf := friction_bound hd ((norm_nonneg _).trans hvz) huv
  rw [motion_zero, motion_zero, motion, motion, add_sub_add_comm, friction_sub,
    add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add hh hf).trans_eq (by ring))


theorem mix_gronwall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u du : ℝ → V} (hH : 0 ≤ H) (hP : 0 ≤ P)
    (h0 : ‖u 0‖ ≤ P) (hu : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (du s) (Icc 0 T) s)
    (hd : ∀ s ∈ Icc 0 T, ‖du s‖ ≤ slope H * ‖u s‖ + (remainder H + 2) * P)
    (ht : t ∈ Icc 0 T) :
    ‖u t‖ ≤ mixGain H T * P ∧ ‖du t‖ ≤ mixSpeed H T * P := by
  have hk := slope_nonneg hH
  have hr := remainder_pos hH
  have hc : ContinuousOn u (Icc 0 T) := fun s hs => (hu s hs).continuousWithinAt
  have hright : ∀ s ∈ Ico 0 T, HasDerivWithinAt u (du s) (Ici s) s := by
    intro s hs
    exact (hu s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hc hright h0
    (fun s hs => hd s (Ico_subset_Icc_self hs)) t ht
  rw [sub_zero] at hg
  have h := hg.trans (gronwallBound_mono hP (by positivity) hk ht.2)
  have hfac := gronwall_factor 1 (slope H) (remainder H + 2) T P
  rw [one_mul] at hfac
  rw [hfac] at h
  have h' : ‖u t‖ ≤ mixGain H T * P :=
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hP)
  exact ⟨h', (hd t ht).trans ((add_le_add
    (mul_le_mul_of_nonneg_left h' hk) le_rfl).trans_eq (by unfold mixSpeed; ring))⟩

/-- All input bounds follow from ordinary two-trajectory estimates,
except the mixed initial value and the coefficient estimate. -/
structure Four (H T ε P : ℝ) (ρ d η : ι → ℝ) (a b c q : ℝ → ℝ)
    (f g y j : ℝ → Modal.State ι) : Prop where
  hH : 0 ≤ H
  small : 0 ≤ ε
  change : 0 ≤ P
  first : Track T ρ d a f
  second : Track T ρ d b g
  firstIdeal : Track T η 0 c y
  secondIdeal : Track T η 0 q j
  freq : ∀ i, |ρ i| ≤ H
  freq_change : ∀ i, |ρ i - η i| ≤ ε
  drag : ∀ i, |d i| ≤ ε
  coeff : ∀ u ∈ Icc 0 T, |a u| ≤ H
  ideal : ∀ u ∈ Icc 0 T, |c u| ≤ H
  coeff_error : ∀ u ∈ Icc 0 T, |a u - c u| ≤ (6*H+1)*ε
  actual_change : ∀ u ∈ Icc 0 T, |a u - b u| ≤ P
  ideal_change : ∀ u ∈ Icc 0 T, |c u - q u| ≤ P
  size : ∀ u ∈ Icc 0 T, ‖j u‖ ≤ H
  state_error : ∀ u ∈ Icc 0 T, ‖g u - j u‖ ≤ ε
  actual_gap : ∀ u ∈ Icc 0 T, ‖f u - g u‖ ≤ P
  ideal_gap : ∀ u ∈ Icc 0 T, ‖y u - j u‖ ≤ P
  initial : ‖f 0 - g 0 - (y 0 - j 0)‖ ≤ ε*P


theorem Four.estimate (h : Four H T ε P ρ d η a b c q f g y j)
    (hm : ∀ u ∈ Icc 0 T, |a u - b u - (c u - q u)| ≤
      6 * H * ‖f u - g u - (y u - j u)‖ + 7 * ε * P)
    (ht : t ∈ Icc 0 T) :
    ‖f t - g t - (y t - j t)‖ ≤ mixGain H T * (ε * P) ∧
    ‖motion ρ d (a t) (f t) - motion ρ d (b t) (g t) -
      (motion η 0 (c t) (y t) - motion η 0 (q t) (j t))‖ ≤ mixSpeed H T * (ε * P) := by
  let u := fun t => f t - g t - (y t - j t)
  let du := fun t => motion ρ d (a t) (f t) - motion ρ d (b t) (g t) -
      (motion η 0 (c t) (y t) - motion η 0 (q t) (j t))
  have hu (s) (hs : s ∈ Icc 0 T) : HasDerivWithinAt u (du s) (Icc 0 T) s :=
    ((h.first s hs).sub (h.second s hs)).sub ((h.firstIdeal s hs).sub (h.secondIdeal s hs))
  have hd (s) (hs : s ∈ Icc 0 T) :
      ‖du s‖ ≤ slope H * ‖u s‖ + (remainder H + 2) * (ε * P) :=
    motion_mixed h.freq h.freq_change h.drag (h.coeff s hs) (h.ideal s hs)
      (h.coeff_error s hs) (h.actual_change s hs) (h.ideal_change s hs)
      (hm s hs) (h.size s hs) (h.state_error s hs) (h.ideal_gap s hs) (h.actual_gap s hs)
  exact mix_gronwall h.hH (mul_nonneg h.small h.change) h.initial hu hd ht

theorem Four.active (h : Four H T ε P ρ d η a b c q f g y j)
    (hn : Fintype.card ι ≤ 3)
    (hu : ∀ u ∈ Icc 0 T, ‖f u‖ ≤ H) (hv : ∀ u ∈ Icc 0 T, ‖g u‖ ≤ H)
    (he : ∀ u ∈ Icc 0 T, ‖f u - y u‖ ≤ ε)
    (hx : ∀ u ∈ Icc 0 T, |(a u - Modal.coeff 0 (f u)) - (b u - Modal.coeff 0 (g u)) -
      ((c u - Modal.coeff 0 (y u)) - (q u - Modal.coeff 0 (j u)))| ≤ ε * P)
    (ht : t ∈ Icc 0 T) :
    ‖f t - g t - (y t - j t)‖ ≤ mixGain H T * (ε * P) ∧
    ‖motion ρ d (a t) (f t) - motion ρ d (b t) (g t) -
      (motion η 0 (c t) (y t) - motion η 0 (q t) (j t))‖ ≤ mixSpeed H T * (ε * P) ∧
    |a t - b t - (c t - q t)| ≤ (6 * H * mixGain H T + 7) * (ε * P) := by
  have hm (u) (hs : u ∈ Icc 0 T) : |a u - b u - (c u - q u)| ≤
      6 * H * ‖f u - g u - (y u - j u)‖ + 7 * ε * P := by
    have hp := coeff_mixed hn 0 (hu u hs) (hv u hs) (he u hs)
      (h.state_error u hs) (h.ideal_gap u hs)
    have hb := (abs_add_le _ _).trans (add_le_add (hx u hs) hp)
    convert hb using 1
    · congr 1
      ring
    · ring
  obtain ⟨h₁,h₂⟩ := h.estimate hm ht
  exact ⟨h₁, h₂, (hm t ht).trans ((add_le_add (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by norm_num) h.hH)) le_rfl).trans_eq (by ring))⟩

end Damping.Arcs
