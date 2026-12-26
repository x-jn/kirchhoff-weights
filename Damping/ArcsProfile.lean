module

public import Damping.ArcsWeighted
public import Damping.ArcsDriven

@[expose] public section

/-!
# Uniform profile and parameter bounds for one actual arc

The data bound H is common to the family. W can be zero on active
coordinates and the square of the physical generation scale on passive
coordinates. The initial sums are the only smallness conditions and
do not involve the number of coordinates.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*}

/-- The elementary bounds needed on the data of a finite arc. -/
structure Window (I : Finset ι) (β H T r : ℝ) (W ρ d : ι → ℝ) : Prop where
  one : 1 ≤ H
  time : 0 ≤ T
  scale : 0 ≤ r
  beta : 0 < β
  upper : β ≤ H
  lower : 1 ≤ H * β
  weight : ∀ i ∈ I, 0 ≤ W i
  freq : ∀ i ∈ I, |ρ i| ≤ H + W i
  square : ∀ i ∈ I, ρ i ^ 2 ≤ H + W i
  damp : ∀ i ∈ I, 0 ≤ d i
  shear : ∀ i ∈ I, d i ≤ |ρ i|
  small : ∀ i ∈ I, d i ≤ r * (H + W i)

def ceiling (H : ℝ) := H * (H * H + 1)

def boost (H T : ℝ) := 2 * Real.exp (H ^ 2 * (H * H + 1) * T)

/-- The dynamical assumptions are the equation and initial bounds only. -/
structure Bounded (I : Finset ι) (β H T r : ℝ) (W ρ d : ι → ℝ)
    (x v : ι → ℝ → ℝ) : Prop extends Window I β H T r W ρ d where
  sol : IsArc I β ρ d x v (Icc 0 T)
  initial : energy I β x v 0 ≤ H
  passive : boost H T * weighted I β W x v 0 ≤ 1

variable {I B A : Finset ι} {β H T r t s : ℝ} {W ρ d : ι → ℝ}
  {x v : ι → ℝ → ℝ}

theorem ceiling_ge (hH : 0 ≤ H) : H ≤ ceiling H :=
  le_mul_of_one_le_right hH (le_add_of_nonneg_left (mul_self_nonneg _))

theorem ceiling_upper (hH : 1 ≤ H) : H + H*H ≤ ceiling H := by
  unfold ceiling
  linarith [mul_le_mul_of_nonneg_right hH (mul_self_nonneg H)]

theorem Window.pos (h : Window I β H T r W ρ d) : 0 < H :=
  zero_lt_one.trans_le h.one

theorem Window.base_coeff (h : Window I β H T r W ρ d) (he : energy I β x v t ≤ H) :
    stiffness I β x t ≤ ceiling H := by
  have hm := (mass_le_energy h.one h.lower I x v t).trans
    (mul_le_mul_of_nonneg_left he h.pos.le)
  exact (add_le_add h.upper ((le_add_of_nonneg_right (mass_nonneg I v t)).trans hm)).trans
    (ceiling_upper h.one)

/-- Conversion from an initial weighted phase sum. No estimate at
positive times is required as input. -/
theorem Window.bounded (h : Window I β H T r W ρ d)
    (hsol : IsArc I β ρ d x v (Icc 0 T)) (he : energy I β x v 0 ≤ H)
    (hw : boost H T * (ceiling H * ∑ i ∈ I, W i * (x i 0 ^ 2 + v i 0 ^ 2)) ≤ 1) :
    Bounded I β H T r W ρ d x v := by
  refine ⟨h, hsol, he, le_trans ?_ hw⟩
  refine mul_le_mul_of_nonneg_left ?_ (by unfold boost; positivity)
  unfold weighted
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [mul_left_comm (ceiling H)]
  refine mul_le_mul_of_nonneg_left ?_ (h.weight i hi)
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (h.base_coeff he) (sq_nonneg _))
    (le_mul_of_one_le_left (sq_nonneg _) (h.one.trans (ceiling_ge h.pos.le)))

theorem Bounded.energy_le (h : Bounded I β H T r W ρ d x v) (ht : t ∈ Icc 0 T) :
    energy I β x v t ≤ H :=
  (h.sol.energy_antitoneOn ordConnected_Icc h.damp (left_mem_Icc.mpr h.time)
    ht ht.1).trans h.initial

theorem Bounded.phase_le (h : Bounded I β H T r W ρ d x v) (ht : t ∈ Icc 0 T) :
    mass I x t + mass I v t ≤ H * H :=
  (mass_le_energy h.one h.lower I x v t).trans
    (mul_le_mul_of_nonneg_left (h.energy_le ht) h.toWindow.pos.le)

theorem Bounded.weighted_le (h : Bounded I β H T r W ρ d x v) (ht : t ∈ Icc 0 T) :
    weighted I β W x v t ≤ boost H T * weighted I β W x v 0 :=
  h.sol.weighted_bound h.beta.le h.one h.lower h.weight h.damp h.toWindow.pos.le
    h.toWindow.pos.le h.initial h.freq ht h.passive

theorem Bounded.weighted_mass (h : Bounded I β H T r W ρ d x v)
    (ht : t ∈ Icc 0 T) :
    (∑ i ∈ I, W i * (x i t ^ 2 + v i t ^ 2)) ≤ H := by
  refine (weighted_mass_le h.one h.lower h.weight x v t).trans ?_
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    ((h.weighted_le ht).trans h.passive) h.toWindow.pos.le

theorem Bounded.total_mass (h : Bounded I β H T r W ρ d x v) (ht : t ∈ Icc 0 T) :
    (∑ i ∈ I, (H + W i) * (x i t ^ 2 + v i t ^ 2)) ≤ ceiling H :=
  (weighted_mass_shift_le h.one h.lower h.weight h.toWindow.pos.le (h.energy_le ht)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((h.weighted_le ht).trans h.passive))
      h.toWindow.pos.le)

theorem Bounded.first (h : Bounded I β H T r W ρ d x v) (ht : t ∈ Icc 0 T) :
    |flux I ρ x v t| ≤ ceiling H :=
  (abs_flux_le h.one h.lower h.weight h.toWindow.pos.le (h.energy_le ht) h.freq).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((h.weighted_le ht).trans h.passive))
      h.toWindow.pos.le)

theorem Bounded.control (h : Bounded I β H T r W ρ d x v) :
    Control (ceiling H) T (stiffness I β x) := by
  have hH := h.toWindow.pos.le
  refine ⟨h.one.trans (ceiling_ge hH), h.time,
    fun _ ht => h.base_coeff (h.energy_le ht), ?_, ?_⟩
  · intro t _
    exact h.lower.trans (mul_le_mul (ceiling_ge hH) (stiffness_ge I β x t) h.beta.le
      (hH.trans (ceiling_ge hH)))
  · intro t ht
    exact ⟨_, h.sol.stiffness_hasDerivWithinAt (Finset.Subset.refl I) ht, h.first ht⟩

theorem abs_two_mul_le (X V : ℝ) : |2 * X * V| ≤ X ^ 2 + V ^ 2 :=
  abs_le.mpr ⟨by linarith [sq_nonneg (X + V)], by linarith [sq_nonneg (X - V)]⟩

private theorem curvature_term {u p a X V M : ℝ} (hH : 1 ≤ H) (hu : |u| ≤ H)
    (ha : 0 ≤ a) (hap : a ≤ |p|) (hp : p ^ 2 ≤ M) :
    |2 * p ^ 2 * (V ^ 2 - u * X ^ 2) - 4 * p * a * X * V| ≤
      2 * (H+1) * (M * (X ^ 2 + V ^ 2)) := by
  have h₀ : 0 ≤ H := by linarith
  have h₁ : |V ^ 2 - u * X ^ 2| ≤ H * (X ^ 2 + V ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg V), abs_mul, abs_of_nonneg (sq_nonneg X)]
    linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg X),
      mul_le_mul_of_nonneg_right hH (sq_nonneg V)]
  have h₂ : |2 * p ^ 2 * (V ^ 2 - u * X ^ 2)| ≤
      2 * M * (H * (X ^ 2 + V ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * p ^ 2 by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) h₁
      (abs_nonneg _) (mul_nonneg (by norm_num) ((sq_nonneg p).trans hp))
  have h₃ : |4 * p * a * X * V| ≤ 2 * M * (X ^ 2 + V ^ 2) := by
    rw [show 4 * p * a * X * V = 2 * (p * a) * (2 * X * V) by ring,
      abs_mul, abs_mul, abs_mul p, abs_of_nonneg ha, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    have ht := mul_le_mul_of_nonneg_left hap (abs_nonneg p)
    rw [← sq, sq_abs] at ht
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ht.trans hp) (by norm_num))
      (abs_two_mul_le _ _) (abs_nonneg _) (mul_nonneg (by norm_num) ((sq_nonneg p).trans hp))
  exact (abs_sub _ _).trans ((add_le_add h₂ h₃).trans_eq (by ring))

theorem Bounded.second (h : Bounded I β H T r W ρ d x v) (ht : t ∈ Icc 0 T) :
    |curvature I β ρ d x v t| ≤ 2 * (ceiling H + 1) * ceiling H := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.total_mass ht)
    (show 0 ≤ 2 * (ceiling H + 1) by have := h.control.pos; positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    curvature_term h.control.one (h.control.abs ht) (h.damp i hi) (h.shear i hi) (h.square i hi)

theorem Bounded.rate_le (h : Bounded I β H T r W ρ d x v) (ht : t ∈ Icc 0 T) :
    rate I d v t ≤ 4 * ceiling H * r := by
  have hH := h.toWindow.pos.le
  have hr := h.scale
  refine (rate_le_of_weighted h.one h.lower h.weight hH (h.energy_le ht) hr h.small).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl (H*H))
    ((h.weighted_le ht).trans h.passive)) (by positivity : 0 ≤ 4 * r * H)).trans_eq ?_
  unfold ceiling
  ring

theorem Bounded.loss_le (h : Bounded I β H T r W ρ d x v) (ht : t ∈ Icc 0 T) :
    0 ≤ loss I d v 0 t ∧ loss I d v 0 t ≤ 4 * ceiling H * T * r := by
  have h' := h.sol.mono (Icc_subset_Icc_right ht.2)
  refine ⟨h'.loss_nonneg ht.1 h.damp, ?_⟩
  have hh := h'.loss_le ht.1 (fun _ hs => h.rate_le (Icc_subset_Icc_right ht.2 hs))
  rw [sub_zero] at hh
  have hH := h.control.pos
  have hr := h.scale
  exact hh.trans ((mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans_eq (by ring))

end Damping.Arcs
