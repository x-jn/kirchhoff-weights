module

public import Damping.Arcs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Physical time on one damped arc -/

noncomputable section
namespace Kirchhoff.Unified.Join
open Damping.Arcs Set

variable {a b L D β : ℝ} {ι : Type*} {I : Finset ι} {ω δ : ι → ℝ}
  {x v : ι → ℝ → ℝ}

def clock (a L t : ℝ) := (t - a) * L

@[simp] theorem clock_left (a L : ℝ) : clock a L a = 0 := by simp [clock]

theorem clock_right (hL : 0 < L) (hb : b = a + D / L) : clock a L b = D := by
  simp only [clock, hb, add_sub_cancel_left, div_mul_cancel₀ _ hL.ne']

theorem clock_maps (hL : 0 < L) (hb : b = a + D / L) :
    MapsTo (clock a L) (Icc a b) (Icc 0 D) := by
  intro t ht
  refine ⟨mul_nonneg (sub_nonneg.mpr ht.1) hL.le, ?_⟩
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hL.le).trans
    (clock_right hL hb).le

theorem clock_deriv (a L t : ℝ) {J : Set ℝ} : HasDerivWithinAt (clock a L) L J t := by
  have h := (((hasDerivAt_id' t).sub_const a).mul_const L).hasDerivWithinAt
    (s := J)
  rw [one_mul] at h
  exact h

theorem physical (hL : 0 < L) (hb : b = a + D / L)
    (h : IsArc I β (fun i => ω i / L) (fun i => δ i / L) x v (Icc 0 D)) :
    IsArc I β ω δ (fun i t => x i (clock a L t)) (fun i t => v i (clock a L t)) (Icc a b) := by
  intro t ht i hi
  obtain ⟨hx, hv⟩ := h _ (clock_maps hL hb ht) i hi
  have hd := clock_deriv a L t (J := Icc a b)
  constructor
  · have h' := hx.comp (h := clock a L) t hd (clock_maps hL hb)
    rw [show ω i / L * v i (clock a L t) * L = ω i * v i (clock a L t) by
      field_simp] at h'
    exact h'
  · have h' := hv.comp (h := clock a L) t hd (clock_maps hL hb)
    rw [show (-(ω i / L) * stiffness I β x (clock a L t) * x i (clock a L t) -
      2 * (δ i / L) * v i (clock a L t)) * L =
      -ω i * stiffness I β x (clock a L t) * x i (clock a L t) -
      2 * δ i * v i (clock a L t) by field_simp] at h'
    exact h'

end Kirchhoff.Unified.Join
