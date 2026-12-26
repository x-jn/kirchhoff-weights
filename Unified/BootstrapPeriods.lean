module

public import Unified.BootstrapLift
public import Damping.TransferAlign

@[expose] public section

/-!
# Actual and model periods on the appended edge

The comparison uses the moving parameters of the model at the source.
The incoming low velocity is controlled by the chart and these two
parameters. The return time uses the separation of the arrival gate.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Damping.Arcs Damping.Transfer
open Weights.Old (Period)

variable {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    {β H T r b m J V z F D S τ a σ ν : ℝ} {W ρ d η : ι → ℝ}
    {x v y w : ι → ℝ → ℝ} {i k : ι}

def alignPrice (H T m J V F : ℝ) :=
  F + liftPrice H m J V + (V + H^2*T)

def periodPrice (H T m ν J V F : ℝ) :=
  alignmentPrice (ceiling H) T ν * alignPrice H T m J V F

theorem moving_aligned (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded A b H T 0 0 η 0 y w)
    (hBA : Disjoint B A) (hc : A.card ≤ 3)
    (hi : i ∈ A) (hx : x i 0 = 0) (hy : y i 0 = 0)
    (hm : 0 < m) (hv : m ≤ |v i 0 + w i 0|)
    (hr : r ≤ z) (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (hj : ∀ j ∈ A.erase i, deviation x v y w j ≤ J*z)
    (hq : dist (parameter (B ∪ A) B β x v 0) (b,energy A b y w 0) ≤ z*V)
    (hρ : ∀ j ∈ B, |ρ j| ≤ H*r*W j) (hρ' : ∀ j ∈ A, |ρ j| ≤ H)
    (hF : 0 ≤ F) (ha : ∀ j ∈ A, |ρ j-η j| ≤ F*r)
    (hd : ∀ j ∈ A, d j ≤ F*r) :
    Aligned A T (alignPrice H T m J V F * z) ρ d η 0
      (stiffness (B ∪ A) β x) (stiffness A b y) x v y w ∧
    Active A (ceiling H) T ρ d (stiffness (B ∪ A) β x) x v ∧
    Active A (ceiling H) T η 0 (stiffness A b y) y w := by
  have hH := h.toWindow.pos
  have hT := h.time
  have hz := h.scale.trans hr
  have hL := liftPrice_nonneg hH.le hm hJ hV
  have hi' := active_input h h' hBA hc hi hx hy hm hv hz hJ hV hj hq
  have hs : |stiffness B β x 0-b| ≤ z*V := by
    rw [Prod.dist_eq] at hq
    exact (Real.dist_eq _ _).symm.trans_le (max_le_iff.mp hq).1
  have hΔ : F*r ≤ alignPrice H T m J V F * z := by
    refine (mul_le_mul_of_nonneg_left hr hF).trans (mul_le_mul_of_nonneg_right ?_ hz)
    unfold alignPrice
    exact (le_add_of_nonneg_right hL).trans (le_add_of_nonneg_right (by positivity))
  have hal : Aligned A T (alignPrice H T m J V F * z) ρ d η 0
      (stiffness (B ∪ A) β x) (stiffness A b y) x v y w := by
    refine ⟨(mul_nonneg hF h.scale).trans hΔ,fun _ hj => (ha _ hj).trans hΔ,?_,?_,?_⟩
    · intro j hj
      rw [Pi.zero_apply,sub_zero,abs_of_nonneg (h.damp j (Finset.subset_union_right hj))]
      exact (hd _ hj).trans hΔ
    · intro j hj
      refine (hi' j hj).trans (mul_le_mul_of_nonneg_right ?_ hz)
      unfold alignPrice
      exact (le_add_of_nonneg_left hF).trans (le_add_of_nonneg_right (by positivity))
    · intro t ht
      refine (h.offset hBA hρ b y ht).trans ?_
      unfold alignPrice
      linarith only [hs,mul_le_mul_of_nonneg_left hr (mul_nonneg (sq_nonneg H) hT),
        mul_nonneg hF hz,mul_nonneg hL hz]
  exact ⟨hal,h.active Finset.subset_union_right hc hρ',h'.ideal_active hc⟩

theorem moving_period (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded A b H T 0 0 η 0 y w)
    (hBA : Disjoint B A) (hc : A.card ≤ 3)
    (hi : i ∈ A) (hx : x i 0 = 0) (hy : y i 0 = 0)
    (hm : 0 < m) (hv : m ≤ |v i 0 + w i 0|)
    (hr : r ≤ z) (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (hj : ∀ j ∈ A.erase i, deviation x v y w j ≤ J*z)
    (hq : dist (parameter (B ∪ A) B β x v 0) (b,energy A b y w 0) ≤ z*V)
    (hρ : ∀ j ∈ B, |ρ j| ≤ H*r*W j) (hρ' : ∀ j ∈ A, |ρ j| ≤ H)
    (hF : 0 ≤ F) (ha : ∀ j ∈ A, |ρ j-η j| ≤ F*r)
    (hd : ∀ j ∈ A, d j ≤ F*r)
    (hk : k ∈ A) (hh : Hit T τ a σ ν (ρ k) (x k) (v k) D)
    (hh' : Hit T τ a σ ν (η k) (y k) (w k) S) :
    Period.Close (Period.ofPhysical (stiffness A b y) S)
      (physical (stiffness (B ∪ A) β x) D) (periodPrice H T m ν J V F * z) := by
  obtain ⟨hal,hx',hy'⟩ := moving_aligned h h' hBA hc hi hx hy hm hv hr hJ hV hj hq hρ hρ' hF ha hd
  rw [periodPrice,mul_assoc]
  exact (aligned_period hal hx' hy' hk hh hh').symm

end Kirchhoff.Unified.Stage.Bootstrap
