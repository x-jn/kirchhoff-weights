module

public import Unified.InverseDecay
public import Unified.InverseAxis

@[expose] public section

/-!
# Testing the old active coordinates on the new prepared lines

The old orbit is compared with its local reference first, in the
pure radius. No exponential damping multiplier enters at the anchor.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive.Slot

open Weights.Inverse Cascade.UniformInverse Damping.Waits
open Cascade.Directions (Op asPair asPair_symm_bound line axis)
open Cascade.Wiring (external_other)
open Cascade.Trial.Active (Periods)

variable {ι : Type} {Y : ι → Type} {N K M W : ℕ} {a R α μ η L B D : ℝ}
    {S U H : ℕ → ℝ} {p : ℕ → ℕ} {kind : Fin N → ι} {I : ∀ k, Y k}
    {X Z : (layout kind S H p).States Y} {T : Bands (layout kind S H p) Y}
    {P Q : Periods Y} {A : Op} (i : Slot (layout kind S H p) I)

theorem old_size (h : Schedule a R U S H) (hp : Allowed S H W p)
    (hμ : α < μ) (hr : Truncation a R α μ η U S)
    (hL : 0 ≤ L) (hB : 2 * D + L * η ≤ B)
    (hx : ‖asPair.symm (i.active Z)‖ ≤ L * i.scale μ)
    (hy : ‖i.active (X-Z)‖ ≤
      radius a R U S H p i.inner * i.scale α * D) :
    ‖asPair.symm (i.active X)‖ ≤ B * radius a R U S H p i.inner * i.scale α := by
  have h₁ := (asPair_symm_bound (i.active (X-Z))).trans
    (mul_le_mul_of_nonneg_left hy (by norm_num))
  rw [map_sub,map_sub] at h₁
  have h₂ := hx.trans (mul_le_mul_of_nonneg_left (i.decay h hp hμ hr) hL)
  refine (norm_le_norm_sub_add _ (asPair.symm (i.active Z))).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
    (h.radius_pos p i.inner).le) (show 0 ≤ i.scale α from (Real.exp_pos _).le)
  linarith only [h₃]

theorem old (h : Schedule a R U S H) (hp : Allowed S H W p)
    (hμ : α < μ) (hr : Truncation a R α μ η U S)
    (hL : 0 ≤ L) (hB : 2 * D + L * η ≤ B)
    (hx : ‖asPair.symm (i.active Z)‖ ≤ L * i.scale μ)
    (hy : ‖i.active (X-Z)‖ ≤
      radius a R U S H p i.inner * i.scale α * D)
    (hd : A.det = 1) (hm : asPair.symm (i.active X) ∈ line A (i.vector P Q))
    (ha : radius a R U S H p i.inner *
      ‖axis A (i.vector P Q) - axis (i.product T) (i.vector P Q)‖ ≤
        weight a R α U S H p K M i.inner) :
    ∃ r : ℝ, ‖asPair.symm (i.active X)‖ ≤ B * r * i.scale α ∧
      i.Reference P Q T X r (weight a R α U S H p K M i.inner) :=
  ⟨_,i.old_size h hp hμ hr hL hB hx hy,Or.inr ⟨A,hd,hm,ha⟩⟩

end Kirchhoff.Unified.Stage.Passive.Slot
