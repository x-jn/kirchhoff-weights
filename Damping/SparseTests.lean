module

public import Damping.SparseBox
public import Unified.StagePassiveArc

@[expose] public section

/-!
# Frequency tests before constructing the prepared trials

Old transfers can be checked at every label, since the frequency box
is available for every finite support. Only the upper frequency factor
is needed to price the test in the old comparison.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Waits

variable {a R α β A F G T m J Y N r κ L : ℝ} {W : ℕ}
    {U S H : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}

theorem FrequencyBox.tests (h : FrequencyBox a R β A F G ω γ U S H)
    (hc : Transfer.Constants G T m J Y N)
    (hb : Transfer.Budget a R α (max A F) G T m J Y N r κ U S H W)
    (hL : A ≤ L) :
    (max A F * total a R U H)^2 ≤ (2*1)⁻¹ ∧
    ∀ i, Passive.Test a R β (γ (ω i)) (ω i) L i.1 := by
  have hN : (2*N)⁻¹ ≤ ((2:ℝ)*1)⁻¹ :=
    inv_anti₀ (by norm_num) (mul_le_mul_of_nonneg_left hc.large zero_le_two)
  refine ⟨hb.shear.trans hN,?_⟩
  intro i
  have hbox := h.boxes (introEdge i+1) 0
  have hi : i ∈ support (introEdge i+1) := mem_support.mpr (Nat.lt_succ_self _)
  have hω := h.labels i
  have hw := hbox.schedule
  refine ⟨hω.pos hw,(hbox.hi i hi).trans (mul_le_mul_of_nonneg_right hL
    (freq_pos hw.rpos hw.apos i.1).le),Transfer.small_shear hc.large (hω.shear hw hb),?_⟩
  have hs := Transfer.shear_ratio_small (γ := γ) hw (le_refl 1)
    (zero_le_one.trans hω.box) (hω.pos hw) hω.inverse hω.sign hω.ceiling hb.shear
  rw [Real.sqrt_one,one_mul] at hs
  have hu : 2 * (γ (ω i) / ω i)^2 ≤ 1 := by
    have hh := hs.trans hN
    linarith only [hh]
  rw [mul_div_assoc,mul_pow,Real.sq_sqrt hbox.beta.le,mul_left_comm]
  exact mul_le_of_le_one_right hbox.beta.le hu

end Damping.Sparse
