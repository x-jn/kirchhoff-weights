module

public import Damping.TransferBasic
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Small-frequency expansion of an ideal monodromy

The estimates are quantitative on a closed time interval. The primitive
of the coefficient is used only to express its period mean.
-/

noncomputable section
namespace Damping.Transfer

variable {T ρ B K : ℝ} {x v z w c p : ℝ → ℝ}

theorem scalar_motion {F G : ℝ → ℝ} {t L : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hF : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt F (G s) (Set.Icc 0 T) s)
    (hG : ∀ s ∈ Set.Icc 0 T, |G s| ≤ L) :
    |F t - F 0| ≤ L*T := by
  have hz : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hL := (abs_nonneg _).trans (hG 0 hz)
  have hh := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    hF (C := L) (by simpa only [Real.norm_eq_abs] using hG) hz ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ht.2 hL)

theorem ideal_motion (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (h : ∀ t ∈ Set.Icc 0 T, DampedAt (Set.Icc 0 T) ρ 0 c x v t)
    (hc : ∀ t ∈ Set.Icc 0 T, |c t| ≤ B)
    (hx : ∀ t ∈ Set.Icc 0 T, |x t| ≤ K) (hv : ∀ t ∈ Set.Icc 0 T, |v t| ≤ K)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |x t - x 0| ≤ ρ*K*T ∧ |v t - v 0| ≤ ρ*B*K*T := by
  constructor
  · refine scalar_motion ht (G := fun s => ρ*v s) (fun s hs => (h s hs).1) ?_
    intro s hs
    rw [abs_mul, abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_left (hv s hs) hρ
  · refine scalar_motion ht (G := fun s => -ρ*c s*x s)
      (fun s hs => by simpa using (h s hs).2) ?_
    intro s hs
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hρ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hc s hs) hρ)
      (hx s hs) (abs_nonneg _) (mul_nonneg hρ hB)

/-- The two off-diagonal coefficients and the diagonal difference have
quadratic remainders. The second column starts at (0,1). -/
theorem ideal_expansion (hρ : 0 ≤ ρ) (hT : 0 ≤ T) (hB : 0 ≤ B) (_hK : 0 ≤ K)
    (h : ∀ t ∈ Set.Icc 0 T, DampedAt (Set.Icc 0 T) ρ 0 c x v t)
    (hf : ∀ t ∈ Set.Icc 0 T, DampedAt (Set.Icc 0 T) ρ 0 c z w t)
    (hp : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt p (c t) (Set.Icc 0 T) t)
    (hp0 : p 0 = 0) (hx0 : x 0 = 1) (hv0 : v 0 = 0) (hz0 : z 0 = 0) (hw0 : w 0 = 1)
    (hc : ∀ t ∈ Set.Icc 0 T, |c t| ≤ B)
    (hx : ∀ t ∈ Set.Icc 0 T, |x t| ≤ K) (hv : ∀ t ∈ Set.Icc 0 T, |v t| ≤ K)
    (hz : ∀ t ∈ Set.Icc 0 T, |z t| ≤ K) (hw : ∀ t ∈ Set.Icc 0 T, |w t| ≤ K) :
    |z T - ρ*T| ≤ ρ^2*B*K*T^2 ∧ |v T + ρ*p T| ≤ ρ^2*B*K*T^2 ∧
    |x T - w T| ≤ 2*ρ^2*B*K*T^2 := by
  have hmem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hfirst (s : ℝ) (hs : s ∈ Set.Icc 0 T) := ideal_motion hρ hB h hc hx hv hs
  have hsecond (s : ℝ) (hs : s ∈ Set.Icc 0 T) := ideal_motion hρ hB hf hc hz hw hs
  constructor
  · have he : |(z T - ρ*T) - (z 0 - ρ*0)| ≤ (ρ*(ρ*B*K*T))*T := by
      refine scalar_motion hmem (F := fun s => z s - ρ*s) (G := fun s => ρ*(w s-1)) ?_ ?_
      · intro s hs
        convert (hf s hs).1.sub
          ((hasDerivWithinAt_id (s := Set.Icc 0 T) (x := s)).const_mul ρ) using 1
        · rfl
        · ring
      · intro s hs
        rw [abs_mul, abs_of_nonneg hρ]
        simpa only [hw0] using mul_le_mul_of_nonneg_left (hsecond s hs).2 hρ
    simpa only [hz0, mul_zero, sub_zero, show ρ*(ρ*B*K*T)*T = ρ^2*B*K*T^2 by ring] using he
  constructor
  · have he : |(v T + ρ*p T) - (v 0 + ρ*p 0)| ≤ (ρ*B*(ρ*K*T))*T := by
      refine scalar_motion hmem (F := fun s => v s + ρ*p s)
        (G := fun s => ρ*c s*(1-x s)) ?_ ?_
      · intro s hs
        convert (h s hs).2.add ((hp s hs).const_mul ρ) using 1
        ring
      · intro s hs
        rw [abs_mul, abs_mul, abs_of_nonneg hρ, abs_sub_comm]
        have he := (hfirst s hs).1
        rw [hx0] at he
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hc s hs) hρ) he (abs_nonneg _)
          (mul_nonneg hρ hB)
    simpa only [hv0, hp0, mul_zero, zero_add, sub_zero,
      show ρ*B*(ρ*K*T)*T = ρ^2*B*K*T^2 by ring] using he
  · have he : |(x T - w T) - (x 0 - w 0)| ≤ (ρ*(ρ*B*K*T)+ρ*B*(ρ*K*T))*T := by
      refine scalar_motion hmem (F := fun s => x s - w s)
        (G := fun s => ρ*v s + ρ*c s*z s) ?_ ?_
      · intro s hs
        convert (h s hs).1.sub (hf s hs).2 using 1
        ring
      · intro s hs
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hρ]
          simpa only [hv0, sub_zero] using mul_le_mul_of_nonneg_left (hfirst s hs).2 hρ
        · rw [abs_mul, abs_mul, abs_of_nonneg hρ]
          have he := (hsecond s hs).1
          rw [hz0, sub_zero] at he
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hc s hs) hρ) he (abs_nonneg _)
            (mul_nonneg hρ hB)
    simpa only [hx0, hw0, sub_self, sub_zero,
      show (ρ*(ρ*B*K*T)+ρ*B*(ρ*K*T))*T = 2*ρ^2*B*K*T^2 by ring] using he

end Damping.Transfer
