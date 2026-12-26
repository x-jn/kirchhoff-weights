module

public import Unified.JoinChain
public import Damping.ArcsDamped
public import Damping.ArcsProfile

@[expose] public section

/-! # From the single return estimates to the budget and the passive bound -/

noncomputable section
namespace Kirchhoff.Unified.Join.Chain
open Set Damping.Arcs

variable {ι : Type*} {ω δ : ι → ℝ} {β K T r ε E : ℝ} {n s : ℕ}
    {C : Chain β ω δ n}

/-- Only the initial energy and weighted moment are required beyond
the spectral inequalities in the window, and the arc equation. -/
def Profile (C : Chain β ω δ n) (K r : ℝ) (s : ℕ) :=
  ∃ W : ι → ℝ, Bounded C.I β K (C.D s) r W (fun i => ω i / C.L s)
    (fun i => δ i / C.L s) (C.x s) (C.v s)

theorem Profile.pay (h : C.Profile K r s) (hD : C.D s ≤ T) :
    C.paid s ≤ 4 * ceiling K * T * r := by
  obtain ⟨W,h⟩ := h
  have ht := h.loss_le (right_mem_Icc.mpr h.time)
  exact ht.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD
    (mul_nonneg (by norm_num) h.control.pos.le)) h.scale)

theorem Profile.component (h : C.Profile K r s) (hD : C.D s ≤ T)
    {i : ι} (hi : i ∈ C.I) (hinit : amp (C.x s i 0) (C.v s i 0) ≤ ε)
    {t : ℝ} (ht : t ∈ Icc 0 (C.D s)) :
    |C.x s i t| ≤ factor (ceiling K) T * ε ∧
    |C.v s i t| ≤ factor (ceiling K) T * ε := by
  obtain ⟨W,h⟩ := h
  have hm : Damped (C.D s) (ω i / C.L s) (δ i / C.L s)
      (stiffness C.I β (C.x s)) (C.x s i) (C.v s i) :=
    fun u hu => h.sol u hu i hi
  have hK := h.control.pos.le
  have hd : factor (ceiling K) (C.D s) ≤ factor (ceiling K) T := by
    unfold factor
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hD (sq_nonneg _))) (by positivity)
  have hv := (h.control.damped (h.damp i hi) hm ht).trans
    (mul_le_mul hd hinit (amp_nonneg ..) (factor_nonneg hK _))
  exact ⟨(le_amp_fst ..).trans hv,(le_amp_snd ..).trans hv⟩

theorem start_pair (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β + 1/2) (he : C.level 0 0 = E)
    {i : ι} (hi : i ∈ C.I) :
    C.x 0 i 0 ^ 2 + C.v 0 i 0 ^ 2 ≤ (2:ℝ)^2 := by
  have hx : C.x 0 i 0 ^ 2 ≤ mass C.I (C.x 0) 0 :=
    Finset.single_le_sum (f := fun j => C.x 0 j 0 ^ 2) (fun _ _ => sq_nonneg _) hi
  have hv : C.v 0 i 0 ^ 2 ≤ mass C.I (C.v 0) 0 :=
    Finset.single_le_sum (f := fun j => C.v 0 j 0 ^ 2) (fun _ _ => sq_nonneg _) hi
  have hprod := mul_nonneg hβ.1.le (mass_nonneg C.I (C.x 0) 0)
  unfold level energy potential at he
  have hz := mass_nonneg C.I (C.v 0) 0
  linarith [hβ.2, sq_nonneg (mass C.I (C.x 0) 0 - 1)]

end Kirchhoff.Unified.Join.Chain
