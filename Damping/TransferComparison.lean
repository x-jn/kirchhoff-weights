module

public import Damping.ArcsRates
public import Damping.TransferFastArc

@[expose] public section

/-!
# The two readings at a join

Evaluate both endpoint states in the units and active set of the
preceding arc. Only the active coordinates need strong comparison.
For the passive part the bounds use its mass jump and its first
frequency moment. The identity for the flux divided by the passive
frequency removes the change of clock exactly.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Arcs
open Finset Real

variable {ι : Type*} {A B I : Finset ι} {x v y w : ι → ℝ → ℝ}
variable {f Ω : ι → ℝ} {t s β C ρ L₁ L₂ ω : ℝ}

def activeGap (I : Finset ι) (x v y w : ι → ℝ → ℝ) (t s : ℝ) :=
  ∑ i ∈ I, (|x i t-y i s| + |v i t-w i s|)

def moment (I : Finset ι) (f : ι → ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) :=
  ∑ i ∈ I, |f i| * (x i t ^ 2 + v i t ^ 2)

theorem moment_nonneg (I : Finset ι) (f : ι → ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) :
    0 ≤ moment I f x v t := sum_nonneg fun _ _ => by positivity

theorem flux_moment (I : Finset ι) (f : ι → ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) :
    |flux I f x v t| ≤ moment I f x v t := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have h : 2 * |x i t| * |v i t| ≤ x i t ^ 2 + v i t ^ 2 := by
    have hh := sq_nonneg (|x i t|-|v i t|)
    rw [sub_sq, sq_abs, sq_abs] at hh
    linarith only [hh]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ = |f i| * (2 * |x i t| * |v i t|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg (f i))

theorem clock_flux (hL : 0 < L₁) (I : Finset ι) (Ω : ι → ℝ)
    (x v : ι → ℝ → ℝ) (t ω : ℝ) :
    flux I (fun i => Ω i / L₁) x v t / (ω/L₁) = flux I Ω x v t / ω := by
  have h : flux I (fun i => Ω i / L₁) x v t = flux I Ω x v t / L₁ := by
    unfold flux
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [h, div_div_div_cancel_right₀ hL.ne']

theorem active_mass (hC : 0 ≤ C)
    (hx : ∀ i ∈ I, |x i t| ≤ C) (hy : ∀ i ∈ I, |y i s| ≤ C)
    (v w : ι → ℝ → ℝ) :
    |mass I x t-mass I y s| ≤ 2*C * activeGap I x v y w t s := by
  unfold mass activeGap
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [show x i t ^ 2 - y i s ^ 2 = (x i t+y i s)*(x i t-y i s) by ring, abs_mul]
  have h := (abs_add_le _ _).trans (add_le_add (hx i hi) (hy i hi))
  rw [← two_mul] at h
  exact mul_le_mul h (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) (by positivity)

theorem active_flux (hC : 0 ≤ C)
    (hf : ∀ i ∈ I, |f i| ≤ C) (hx : ∀ i ∈ I, |x i t| ≤ C) (hw : ∀ i ∈ I, |w i s| ≤ C)
    (v y : ι → ℝ → ℝ) :
    |flux I f x v t - flux I f y w s| ≤ 2*C^2 * activeGap I x v y w t s := by
  unfold flux activeGap
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have he : 2 * x i t * (f i * v i t) - 2 * y i s * (f i * w i s) =
      2 * f i * ((x i t-y i s)*w i s + x i t*(v i t-w i s)) := by ring
  rw [he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hb := (abs_add_le ((x i t-y i s)*w i s) (x i t*(v i t-w i s)))
  rw [abs_mul, abs_mul] at hb
  have hd := hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hw i hi) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hx i hi) (abs_nonneg _)))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hf i hi) (by norm_num))
    hd (abs_nonneg _) (by positivity)).trans_eq (by ring)

section
variable [DecidableEq ι]

theorem joined_stiffness (hC : 0 ≤ C) (hAB : Disjoint A B)
    (hx : ∀ i ∈ A, |x i t| ≤ C) (hy : ∀ i ∈ A, |y i s| ≤ C)
    (β : ℝ) (v w : ι → ℝ → ℝ) :
    |stiffness (A ∪ B) β x t - stiffness (A ∪ B) β y s| ≤
      2*C * activeGap A x v y w t s + |mass B x t - mass B y s| := by
  rw [stiffness, stiffness, add_sub_add_left_eq_sub, mass_union hAB, mass_union hAB,
    add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (active_mass hC hx hy v w) le_rfl)

theorem joined_flux (hC : 0 ≤ C) (hAB : Disjoint A B)
    (hf : ∀ i ∈ A, |f i| ≤ C) (hx : ∀ i ∈ A, |x i t| ≤ C) (hw : ∀ i ∈ A, |w i s| ≤ C)
    (v y : ι → ℝ → ℝ) :
    |flux (A ∪ B) f x v t - flux (A ∪ B) f y w s| ≤
      2*C^2 * activeGap A x v y w t s + (moment B f x v t + moment B f y w s) := by
  have hu (x v : ι → ℝ → ℝ) (u : ℝ) :
      flux (A ∪ B) f x v u = flux A f x v u + flux B f x v u := sum_union hAB
  rw [hu, hu, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (active_flux hC hf hx hw v y)
    ((abs_sub _ _).trans (add_le_add (flux_moment ..) (flux_moment ..))))

/-- The same physical label at the two endpoints can have very different
scaled derivatives. The first state is the prescribed next state, the
second the attained endpoint. All bounds use the earlier unit L₁. -/
theorem join_estimate (hC : 0 ≤ C) (hAB : Disjoint A B)
    (hL : 0 < L₁) (hL' : 0 < L₂) (hρ : 1 ≤ ω/L₁)
    (hf : ∀ i ∈ A, |Ω i / L₁| ≤ C)
    (hx : ∀ i ∈ A, |x i t| ≤ C) (hy : ∀ i ∈ A, |y i s| ≤ C)
    (hw : ∀ i ∈ A, |w i s| ≤ C) (β : ℝ) (v : ι → ℝ → ℝ) :
    |stiffness (A ∪ B) β x t - stiffness (A ∪ B) β y s| +
      |flux (A ∪ B) (fun i => Ω i/L₂) x v t / (ω/L₂) -
       flux (A ∪ B) (fun i => Ω i/L₁) y w s / (ω/L₁)| ≤
      (2*C+2*C^2) * activeGap A x v y w t s + |mass B x t - mass B y s| +
      (moment B (fun i => Ω i/L₁) x v t + moment B (fun i => Ω i/L₁) y w s) := by
  rw [clock_flux hL', ← clock_flux hL, ← sub_div, abs_div,
    abs_of_pos (zero_lt_one.trans_le hρ)]
  have h₁ := joined_stiffness hC hAB hx hy β v w
  have h₂ := joined_flux (f := fun i => Ω i / L₁) hC hAB hf hx hw v y
  exact (add_le_add h₁ ((div_le_self (abs_nonneg _) hρ).trans h₂)).trans_eq (by ring)

end
end Damping.Transfer
