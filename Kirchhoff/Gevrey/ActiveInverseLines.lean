module

public import Kirchhoff.Gevrey.ActiveInverseAligned
public import Kirchhoff.Gevrey.ScaleBox

@[expose] public section

/-!
# Exterior row costs in the matching comparison

The derivative of an old projected line has one factor of the number
of returns. It multiplies a passive radius. At recent labels the direct
bound by the two radii is smaller than the required tolerance.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ActiveInverse

open Cascade Cascade.Trial Cascade.Trial.Active Cascade.EdgeTypes
open Cascade.Gluing (Pair)
open Aligned Filter
open scoped Classical

variable {B : Box} {K J R R' m W L N N' n : ℕ} {w v v' : ℕ → ℕ} {p : Pattern B K}
    {η C b M D δ d : ℝ}

theorem eventually_common_large (B : Box) (K n : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ {v v' : ℕ → ℕ}, Causal.Window K (B.base J) v →
      Causal.Window K (B.base J) v' → ∀ m j, n ≤ common (B.base J) m v v' j := by
  filter_upwards [eventually_ge_atTop (2*n)] with J hn v v' hv hv' m j
  have ht : 2*n ≤ J^2 := hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have h₁ := Scale.window_ge B.ha B.hshift B.hratio hv j
  have h₂ := Scale.window_ge B.ha B.hshift B.hratio hv' j
  have h₃ : J^2 ≤ B.base J j := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]
    exact Scale.H_sq_le B.ha B.hshift B.hratio J (j/4)
  unfold common
  split <;> omega

variable (P : Plan m W L N w v) (Q : Plan m W L N' w v')
    {x : Table N v Pair} {y : Table N' v' Pair} {Φ : Boundary N v} {Ψ : Boundary N' v'}

def OldLines (B : Box) (K J : ℕ) (Φ : Boundary N v) (Ψ : Boundary N' v') (M D : ℝ) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode L, Old m K i.val →
    i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
      ‖pullLines P Φ s i - pullLines Q Ψ s i‖ ≤ M * B.H J i.val.1 * D

theorem pull_cap (hx : x ∈ (p.data J R N v).box) (s : Node L w) (hs : Endpoint s)
    (i : Mode L) (hi : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    ‖pull P x s i‖ ≤ B.rad J i.val.1 :=
  hx.2.1 (P.embed s) (P.endpoint_external hs hi he) (P.embedMode i)
    (by rw [P.chart_embed]; exact he)

theorem OldLines.cost (h : OldLines P Q B K J Φ Ψ M D)
    (hx : x ∈ (p.data J R N v).box) (hy : y ∈ (p.data J R' N' v').box)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hd : 0 ≤ d) (hscale : Scale.Estimates B K J C δ)
    (h₁ : M * δ ≤ d) (h₂ : 2 * δ ≤ M)
    (s : Node L w) (hs : Endpoint s) (i : Mode L) (hi : i.val ∈ activeAt (edge s))
    (he : i.val ∉ supportAt (chart s)) :
    ‖pullLines P Φ s i - pullLines Q Ψ s i‖ * ‖pull Q y s i‖ ≤
        M * B.tol J (m/4) + d*D ∨
      ‖pull P x s i‖ + ‖pull Q y s i‖ ≤ M * B.tol J (m/4) + d*D := by
  have ht := (Scale.tol_pos B.ha₀ J (m/4)).le
  have hcap := pull_cap Q hy s hs i hi he
  by_cases ho : Old m K i.val
  · left
    have hl := h s hs i ho hi he
    apply (mul_le_mul hl hcap (norm_nonneg _) ((norm_nonneg _).trans hl)).trans
    apply le_add_of_nonneg_of_le (mul_nonneg hM ht)
    rw [mul_right_comm _ D, mul_assoc M]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hscale.derivative _) hM).trans h₁) hD
  · right
    apply (add_le_add (pull_cap P hx s hs i hi he) hcap).trans
    apply le_add_of_le_of_nonneg _ (mul_nonneg hd hD)
    have hk : m/4 ≤ i.val.1 + (K+3) := by unfold Old at ho; omega
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_left (hscale.recent _ _ hk) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ ht)


/-- Only the two a priori residual estimates depend on the nonlinear
comparison. Choose d first and then fix the common bound M for the
remaining constants. -/
theorem PhysicalEstimate.eventually_aligned (h : PhysicalEstimate p η n C) (hC : 0 < C) :
    ∃ d : ℝ, 0 < d ∧ ∀ M : ℝ, 0 < M →
      ∀ᶠ J : ℕ in atTop, ∀ {m W L N N' R R' : ℕ} {w v v' : ℕ → ℕ}
        (P : Plan m W L N w v) (Q : Plan m W L N' w v') {x : Table N v Pair}
        {y : Table N' v' Pair} {Φ : Boundary N v} {Ψ : Boundary N' v'} {D : ℝ},
        (∀ j, n ≤ w j) → 0 < m → x ∈ (p.data J R N v).box → y ∈ (p.data J R' N' v').box →
        Starts p x → Starts p y → SelectedOf Φ x → SelectedOf Ψ y →
        Close p.route Φ η → (∀ s i z, ‖Φ s i z‖ ≤ ‖z‖) → 0 ≤ D →
        StepDefect I (kind_card p.p p.tag) p.jac (pull P x - pull Q y)
          (M * B.tol J (m/4) + d*D) →
        OldLines P Q B K J Φ Ψ M D →
        (∀ s : Node L w, Final s →
          ‖pull P x s (core s) - pull Q y s (core s)‖ ≤ M * B.tol J (m/4) + d*D) →
        ∀ s, ∀ i : Mode L, i.val ∈ activeAt (edge s) →
          ‖pull P x s i - pull Q y s i‖ ≤ C*M * B.tol J (m/4) + D/4 := by
  let d := 1/(4*C)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro M hM
  let δ := min (d/M) (M/2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h₁ : M * δ ≤ d := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (min_le_left ..)
  have h₂ : 2 * δ ≤ M := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp (min_le_right ..)
  filter_upwards [Scale.eventually_estimates B K 0 hδ] with J hscale
  intro m W L N N' R R' w v v' P Q x y Φ Ψ D hw hm hx hy hsx hsy hpx hpy hc hn hD hr hl hT s i hi
  have hb := add_nonneg (mul_nonneg hM.le (Scale.tol_pos B.ha₀ J (m/4)).le) (mul_nonneg hd.le hD)
  have hline := hl.cost P Q hx hy hM.le hD hd.le hscale h₁ h₂
  refine (h.aligned P Q hw hm hx hy hsx hsy hpx hpy hc hn hb hr hline hT s i hi).trans_eq ?_
  unfold d
  field_simp

#print axioms PhysicalEstimate.eventually_aligned

end Kirchhoff.Gevrey.ActiveInverse
