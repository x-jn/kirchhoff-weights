module

public import Kirchhoff.Slow.SplitInverse
public import Kirchhoff.Dynamics.Hyperbolic

@[expose] public section

/-!
# The bounded inverse for the limiting planar problem

At a saddle the unstable multiplier is used in reverse time. The scalar
hypotheses of the pendulum calculations then give the two contraction
operators required by the finite-row argument.
-/

noncomputable section
open Filter Function
open scoped Topology BoundedContinuousFunction

namespace Kirchhoff.Slow.Inverse

open Kirchhoff.Hyperbolic

abbrev Matrix₂ := Plane →L[ℝ] Plane
abbrev Basis₂ := Plane ≃L[ℝ] Plane
abbrev Seq₂ := ℤ →ᵇ Plane

/-- A limiting saddle in a fixed basis, with the unstable coordinate first. -/
def SaddleEnd (A : ℤ → Matrix₂) (l : Filter ℤ) : Prop :=
  ∃ (T : Matrix₂) (E : Basis₂) (u s : ℝ), Tendsto A l (𝓝 T) ∧
    1 < |u| ∧ |s| < 1 ∧ ∀ x : Plane, E.symm (T (E x)) = (u*x.1, s*x.2)

/-- Uniform control of the two rows of a step in a fixed end basis. -/
def RowsAt (A : Matrix₂) (E : Basis₂) (u q : ℝ) : Prop :=
  ∀ x y : Plane,
    |x.1 + (y.1 - (E.symm (A (E x))).1) / u| ≤ q * max ‖x‖ ‖y‖ ∧
    |(E.symm (A (E x))).2| ≤ q * ‖x‖


private def mult (r : ℝ) : ℝ →L[ℝ] ℝ := r • (1 : ℝ →L[ℝ] ℝ)

private theorem norm_mult_lt {r : ℝ} (hr : |r| < 1) : ‖mult r‖ < 1 := by
  have h : ‖mult r‖ ≤ |r| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro x
    change ‖r * x‖ ≤ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact h.trans_lt hr

private theorem split_multipliers {T : Matrix₂} {E : Basis₂} {u s : ℝ}
    (hu : 1 < |u|) (hd : ∀ x : Plane, E.symm (T (E x)) = (u*x.1, s*x.2)) :
    ∀ x : Plane, mult u⁻¹ (E.symm (T (E x))).1 = x.1 ∧
      (E.symm (T (E x))).2 = mult s x.2 := by
  have hu' : u ≠ 0 := abs_pos.mp (zero_lt_one.trans hu)
  intro x
  rw [hd]
  exact ⟨inv_mul_cancel_left₀ hu' _,rfl⟩

theorem SaddleEnd.toSplit {A : ℤ → Matrix₂} {l : Filter ℤ} (h : SaddleEnd A l) :
    SplitInverse.SaddleEnd A l := by
  obtain ⟨T,E,u,s,ht,hu,hs,hd⟩ := h
  exact ⟨T,E,mult u⁻¹,mult s,ht,
    norm_mult_lt (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hu), norm_mult_lt hs,
    split_multipliers hu hd⟩

/-- The operator-norm error in a fixed basis tends to zero, without a common
bound on the condition numbers of different limiting problems. -/
theorem eventually_close {A : ℤ → Matrix₂} {l : Filter ℤ} {T : Matrix₂}
    (h : Tendsto A l (𝓝 T)) (E : Basis₂) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, ∀ x, ‖E.symm (A n (E x)) - E.symm (T (E x))‖ ≤ δ * ‖x‖ := by
  exact SplitInverse.eventually_close h E hδ

/-- In the unstable coordinate the next input is divided by the expanding
multiplier. In the stable coordinate the usual forward update contracts. -/
theorem eventually_rows {A : ℤ → Matrix₂} {l : Filter ℤ} {T : Matrix₂}
    (h : Tendsto A l (𝓝 T)) (E : Basis₂) {u s : ℝ}
    (hu : 1 < |u|) (hs : |s| < 1)
    (hd : ∀ x : Plane, E.symm (T (E x)) = (u*x.1, s*x.2)) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ᶠ n in l, RowsAt (A n) E u q := by
  have hu' : ‖mult u⁻¹‖ < 1 := norm_mult_lt (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hu)
  obtain ⟨q,hq,hq',hr⟩ := SplitInverse.eventually_rows h E hu' (norm_mult_lt hs)
    (split_multipliers hu hd)
  refine ⟨q,hq,hq',?_⟩
  filter_upwards [hr] with n hn
  intro x y
  have hr' := hn x y
  change ‖x.1 + u⁻¹ * (y.1 - (E.symm (A n (E x))).1)‖ ≤ _ ∧ _ at hr'
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, mul_comm u⁻¹, ← div_eq_mul_inv] at hr'

/-- Inverse of the limiting slow difference operator, bundled together with
its linearity, continuity and continuous inverse. -/
theorem bounded_inverse {A : ℤ → Matrix₂}
    (hL : SaddleEnd A atBot) (hR : SaddleEnd A atTop)
    (hk : TrivialKernel (fun n x ↦ A n x)) :
    ∃ G : Seq₂ ≃L[ℝ] Seq₂, ∀ (b : Seq₂) (k : ℤ),
      G b (k+1) = A k (G b k) + b (k+1) := by
  exact SplitInverse.bounded_inverse hL.toSplit hR.toSplit hk

/-- A constant hyperbolic end has no bounded homogeneous solution
except zero. Both directions follow by contracting the same sup norm. -/
theorem constant_kernel {T : Matrix₂} (E : Basis₂) {u s : ℝ}
    (hu : 1 < |u|) (hs : |s| < 1)
    (hd : ∀ x : Plane, E.symm (T (E x)) = (u*x.1, s*x.2)) :
    TrivialKernel (fun _ x ↦ T x) := by
  have hu' : ‖mult u⁻¹‖ < 1 := norm_mult_lt (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hu)
  exact SplitInverse.constant_kernel E hu' (norm_mult_lt hs) (split_multipliers hu hd)

/-- The same theorem applies to the two constant schedules. -/
theorem constant_inverse {T : Matrix₂} (E : Basis₂) {u s : ℝ}
    (hu : 1 < |u|) (hs : |s| < 1)
    (hd : ∀ x : Plane, E.symm (T (E x)) = (u*x.1, s*x.2)) :
    ∃ G : Seq₂ ≃L[ℝ] Seq₂, ∀ (b : Seq₂) (k : ℤ),
      G b (k+1) = T (G b k) + b (k+1) :=
  bounded_inverse (A := fun _ ↦ T) ⟨T,E,u,s,tendsto_const_nhds,hu,hs,hd⟩
    ⟨T,E,u,s,tendsto_const_nhds,hu,hs,hd⟩ (constant_kernel E hu hs hd)

end Kirchhoff.Slow.Inverse
