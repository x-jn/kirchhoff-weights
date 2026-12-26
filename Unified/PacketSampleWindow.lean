module

public import Damping.TransferAlign

@[expose] public section

/-!
# A measured period and an ideal zero within its gate

Only the actual crossing needs a derivative bound on the common
window. The ideal zero may come from a different calibrated gate.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Arcs Set
open Kirchhoff.Cascade.ShortArcs (slope_lower)
open Kirchhoff.Weights.Old (Period)

variable {T τ r σ m ρ d ε D S H : ℝ} {c b x v : ℝ → ℝ}

theorem difference_zero (h : Hit T τ r σ m ρ x v D)
    (hx : Damped T ρ d c x v) (h₂ : S ∈ Icc (τ-r) (τ+r))
    (hxy : |x S| ≤ ε) : |D-S| ≤ ε/m := by
  have h₁ := Ioo_subset_Icc_self h.arrival
  have h₃ := h.toGate.signed hx
  have h₄ := (h.toGate.abs_mul _).trans_le hxy
  rw [le_div_iff₀ h.margin]
  rcases le_total D S with hDS | hSD
  · rw [abs_of_nonpos (sub_nonpos.mpr hDS)]
    have hh := slope_lower (x' := fun u => σ * (ρ * v u))
      hDS h₁.1 h₂.2 h₃ h.sign_speed
    rw [h.zero] at hh
    linarith only [hh, (abs_le.mp h₄).2]
  rw [abs_of_nonneg (sub_nonneg.mpr hSD)]
  have hh := slope_lower (x' := fun u => σ * (ρ * v u))
    hSD h₂.1 h₁.2 h₃ h.sign_speed
  rw [h.zero] at hh
  linarith only [hh, (abs_le.mp h₄).1]

theorem window_period {ι : Type*} {A : Finset ι} {f g η : ι → ℝ}
    {X V Y W : ι → ℝ → ℝ} {i : ι}
    (p : Aligned A T ε f g η 0 c b X V Y W)
    (h : Active A H T f g c X V) (h' : Active A H T η 0 b Y W)
    (hi : i ∈ A) (hx : Hit T τ r σ m (f i) (X i) (V i) D)
    (hs : S ∈ Icc (τ-r) (τ+r)) (hy : Y i S = 0) :
    Period.Close (Period.ofPhysical (extend T c) D) (Period.ofPhysical b S)
      (alignmentPrice H T m * ε) := by
  have hu := Ioo_subset_Icc_self (hx.toGate.inside hs)
  have hv := (le_amp_fst ..).trans (p.pair h h' hi hu)
  rw [hy,sub_zero] at hv
  have ht := difference_zero hx (h.solves _ hi) hs hv
  rw [← div_mul_eq_mul_div] at ht
  have hD : Icc (0:ℝ) D ⊆ Icc 0 T := Icc_subset_Icc_right hx.mem.2
  have hS : Icc (0:ℝ) S ⊆ Icc 0 T := Icc_subset_Icc_right hu.2
  rw [alignmentPrice,mul_assoc]
  refine Period.Close.of_physical hx.mem.1 hu.1 h.control.pos.le ?_ ?_
    (ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) p.nonneg)) ?_
  · intro t ht s hs
    rw [extend_eq c (hD ht),extend_eq c (hD hs)]
    exact h.control.increment (hD ht) (hD hs)
  · exact fun _ ht _ hs => h'.control.increment (hS ht) (hS hs)
  intro t hv
  have hm := hD (show t ∈ Icc (0:ℝ) D from ⟨hv.1,hv.2.trans (min_le_left _ _)⟩)
  rw [extend_eq _ hm]
  exact (p.coeff h h' hm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) p.nonneg)

end Damping.Transfer
