module

public import Damping.SpectralScale
public import Unified.Criterion

@[expose] public section

/-!
# Dilation of the weight and the damping

Here b is the reciprocal of the dilation in the operator reduction,
so 0 < b ≤ 1. Frequencies are multiplied by b. Both data weights and
damping are evaluated at the original frequency, and the damping is
also multiplied by b. The integral test is compared on two geometric
grids with the same ratio.
-/

noncomputable section
namespace Damping.Spectral.Dilation

open Kirchhoff.Threshold
open Set

def drag (b : ℝ) (γ : ℝ → ℝ) (x : ℝ) := b * γ (x/b)
def test (b : ℝ) (φ : ℝ → ℝ) (x : ℝ) := φ (x/b)

variable {γ φ : ℝ → ℝ} {b : ℝ}

theorem drag_at (hb : 0 < b) (γ : ℝ → ℝ) (x : ℝ) :
    drag b γ (b*x) = b * γ x := by rw [drag,mul_div_cancel_left₀ _ hb.ne']

theorem test_at (hb : 0 < b) (φ : ℝ → ℝ) (x : ℝ) :
    test b φ (b*x) = φ x := by rw [test,mul_div_cancel_left₀ _ hb.ne']

theorem one_le_div (hb : 0 < b) (hb' : b ≤ 1) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x/b :=
  (le_div_iff₀ hb).mpr (by rw [one_mul]; exact hb'.trans hx)

theorem weight (hb : 0 < b) (hb' : b ≤ 1) (hφ : Weight φ) :
    Weight (test b φ) :=
  ⟨fun _ hx _ hy h => hφ.1 (one_le_div hb hb' hx) (one_le_div hb hb' hy)
    (div_le_div_of_nonneg_right h hb.le),
   fun _ hx => hφ.2 _ (one_le_div hb hb' hx)⟩

theorem regular (hb : 0 < b) (hb' : b ≤ 1) (hγ : RegularDamping γ) :
    RegularDamping (drag b γ) := by
  have hg : RegularDamping (fun x => γ (x/b)) := by
    obtain ⟨hm,hp,θ,hθ,hr⟩ := hγ
    refine ⟨fun x hx y hy h => hm (div_nonneg hx hb.le) (div_nonneg hy hb.le)
      (div_le_div_of_nonneg_right h hb.le),fun x hx => hp _ (div_nonneg hx hb.le),θ,hθ,?_⟩
    have hpow := Real.rpow_pos_of_pos hb θ
    have he (z : ℝ) (hz : 1 ≤ z) :
        z ^ θ / (1 + γ (z/b)) = b ^ θ * ((z/b) ^ θ / (1 + γ (z/b))) := by
      rw [Real.div_rpow (zero_le_one.trans hz) hb.le,← mul_div_assoc,
        mul_div_cancel₀ _ hpow.ne']
    intro x hx y hy h
    dsimp only
    rw [he x hx, he y hy]
    exact mul_le_mul_of_nonneg_left
      (hr (one_le_div hb hb' hx) (one_le_div hb hb' hy)
        (div_le_div_of_nonneg_right h hb.le)) hpow.le
  exact hg.reduce hb.le hb'

theorem integral (hb : 0 < b) (hb' : b ≤ 1) (hγ : RegularDamping γ) (hφ : Weight φ)
    (hi : Waits.criterion γ φ < ⊤) :
    Waits.criterion (drag b γ) (test b φ) < ⊤ := by
  have h₂ : (1:ℝ) < 2 := by norm_num
  have hsum := (sampling_iff hγ (weight_iff.mp hφ) (one_le_div hb hb' le_rfl) h₂).mp hi
  apply (sampling_iff (regular hb hb' hγ) (weight_iff.mp (weight hb hb' hφ)) le_rfl h₂).mpr
  simp only [one_mul,drag,test]
  refine Summable.of_nonneg_of_le ?_ ?_ (hsum.mul_left (1/b))
  · intro j
    have hr := one_le_div hb hb' (one_le_pow₀ h₂.le (n := j))
    have hg := hγ.2.1 _ (zero_le_one.trans hr)
    have hf := hφ.2 _ hr
    positivity
  intro j
  have hr := one_le_div hb hb' (one_le_pow₀ h₂.le (n := j))
  have hg := hγ.2.1 _ (zero_le_one.trans hr)
  have hf := hφ.2 _ hr
  have he := mul_le_of_le_one_left hg hb'
  rw [show (1/b)*(2:ℝ)^j = 2^j/b by ring]
  refine (div_le_div_of_nonneg_right (mul_le_mul (add_le_add le_rfl he)
    (add_le_add le_rfl he) (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  field_simp

end Damping.Spectral.Dilation
