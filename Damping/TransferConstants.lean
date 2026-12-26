module

public import Damping.TransferTamePast
public import Damping.TransferMeasured

@[expose] public section

/-!
# Local constants, bandwidth and lower scale

All constants entering the passive width can be selected using just
the fixed chain and its neighborhoods. The cap on extra outgoing
returns and the tame error tolerance enter only at the last stage.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Waits Kirchhoff.Unified.Stage
open Filter Real

/-- C bounds the local data, T the common time window and m the
crossing speed. J controls the charts, Y controls the periods and
M controls the actual and normalized coefficient ranges. -/
structure Constants (C T m J Y M : ℝ) : Prop where
  one : 1 ≤ C
  time : 0 ≤ T
  margin : 0 < m
  chart : 1+C^2*T ≤ J
  valid : 1 ≤ Y
  align : alignmentPrice (Arcs.ceiling C) T m * J ≤ Y
  period : Y^2 ≤ M
  high : Real.exp 1 ≤ M
  stop : T ≤ M
  bound : Arcs.ceiling C ≤ M
  curvature : 2*(Arcs.ceiling C + 1)*Arcs.ceiling C ≤ M

variable {a α B C T m J Y M r R κ : ℝ} {U S H : ℕ → ℝ} {W : ℕ}

theorem Constants.pos (h : Constants C T m J Y M) : 0 < M := (Real.exp_pos _).trans_le h.high

theorem Constants.large (h : Constants C T m J Y M) : 1 ≤ M :=
  (Real.one_le_exp zero_le_one).trans h.high

theorem Constants.chart_one (h : Constants C T m J Y M) : 1 ≤ J :=
  (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) h.time)).trans h.chart

theorem eventually_constants (hC : 1 ≤ C) (ht : 0 ≤ T) (hm : 0 < m) :
    ∀ᶠ J : ℝ in atTop, ∀ᶠ Y : ℝ in atTop, ∀ᶠ M : ℝ in atTop, Constants C T m J Y M := by
  filter_upwards [eventually_ge_atTop (1+C^2*T)] with J hj
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (alignmentPrice (Arcs.ceiling C) T m * J)] with Y hy he
  filter_upwards [eventually_ge_atTop (Y^2), eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T,
    eventually_ge_atTop (Arcs.ceiling C), eventually_ge_atTop (2*(Arcs.ceiling C+1)*Arcs.ceiling C)]
    with M h₁ h₂ h₃ h₄ h₅
  exact ⟨hC, ht, hm, hj, hy, he, h₁, h₂, h₃, h₄, h₅⟩

structure Budget (a R α B C T m J Y M r κ : ℝ) (U S H : ℕ → ℝ) (W : ℕ) : Prop where
  wait : (W:ℝ)+1 ≤ S 0
  shear : (B*total a R U H)^2 ≤ (2*M)⁻¹
  start : Real.log (oldConst M r B) ≤ α/32 * S 0
  drift : 2*Y^2*κ ≤ 1
  jump : junctionPrice C (Modal.Guide.chartPrice C J T m) M * κ ≤ 1

theorem eventually_budget {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} {δ : ℝ → ℝ}
    (h : Family a 𝒰 𝒮 ℋ) (hc : Constants C T m J Y M) (hα : 0 < α)
    (hδ : Tendsto δ atTop (nhds 0)) (B r : ℝ) (W : ℕ) :
    ∀ᶠ R : ℝ in atTop, Budget a R α B C T m J Y M r (δ R) (𝒰 R) (𝒮 R) (ℋ R) W := by
  have hp (d : ℝ) : ∀ᶠ R : ℝ in atTop, d * δ R ≤ 1 := by
    have h₀ := hδ.const_mul d
    rw [mul_zero] at h₀
    exact h₀.eventually_le_const zero_lt_one
  filter_upwards [large_scale h hα hc.pos r B W, hp (2*Y^2),
    hp (junctionPrice C (Modal.Guide.chartPrice C J T m) M)] with R hR hd hj
  exact ⟨hR.1, hR.2.2, hR.2.1, hd, hj⟩

end Damping.Transfer
