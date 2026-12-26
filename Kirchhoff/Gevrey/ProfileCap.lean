module

public import Kirchhoff.Gevrey.Profile
public import Kirchhoff.Gevrey.ProfileCapCore

@[expose] public section

/-!
# Small aggregate cost in the slow far future

For every real logarithmic exponent p > 1 choose a power strictly between
1/p and 1. The reduced profile remains summable and the extra geometric
factor absorbs the loss at the label under consideration.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarSum

open Real Filter

variable {a : ℝ} {L : Shift}

theorem profile_cap (ha : 1 < a) (hL : 0 < L.x) (W : ℝ) (hw : 0 ≤ W)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ J : ℝ in atTop, ∀ l : ℕ, ∀ s : Finset ℕ,
      (∑ j ∈ s, min 1 (W * J^2 * a^l * profile L j)) ≤ δ * (J^2 * a^l * profile L l) := by
  have ht : 1 / L.p < 1 := (div_lt_iff₀ L.pos).mpr (by simpa using L.hp)
  obtain ⟨θ, hθ, hθ'⟩ := exists_between ht
  have hθ₀ := (one_div_pos.mpr L.pos).trans hθ
  have hq := (div_lt_iff₀' L.pos).mp hθ
  let Q : Shift := ⟨L.x, L.p * θ, hq⟩
  let b := a ^ (2 * (1 - θ))
  have hb : 1 < b := Real.one_lt_rpow ha (by linarith)
  refine profile_cap_of_bounds ha hL hθ₀ hθ' (F := profileFactor b L)
    (total_pos Q).le ?_ ?_ W hw hd
  · intro l
    have ha' := zero_lt_one.trans ha
    calc
      _ ≤ (a^l)^θ * (profileFactor b L * (√(b^l) * profile L l)) :=
        le_mul_of_one_le_right (by positivity) (profile_dominated hb hL l)
      _ = profileFactor b L * ((a^l)^θ * √(b^l) * profile L l) := by ring
      _ = _ := by rw [profile_sqrt_identity ha θ l]
  · intro s
    rw [profile_power_sum hL hq s]
    exact profile_sum (L := Q) hL s

#print axioms profile_cap

end Kirchhoff.Gevrey.FarSum
