module

public import Damping.Dini
public import Damping.OsgoodRunning
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# A sharp criterion using arbitrary finite partitions

For a finite damping integral, every partition sum is bounded by a
nonnegative decreasing integral remainder. This also gives an equivalence
for discontinuous weights, for which a Stieltjes convention would otherwise
need to be specified.
-/

open Set MeasureTheory

namespace Damping.Dini

private theorem inv_sq_integral {a : ℝ} (ha : 0 < a) (C : ℝ) :
    IntegrableOn (fun x : ℝ => C / x ^ 2) (Ioi a) ∧
    (∫ x in Ioi a, C / x ^ 2) = C / a := by
  have hlt : (-2 : ℝ) < -1 := by norm_num
  have hfun : EqOn (fun x : ℝ => C * x ^ (-2 : ℝ)) (fun x => C / x ^ 2) (Ioi a) := by
    intro x hx
    dsimp only
    rw [Real.rpow_neg (ha.trans (mem_Ioi.1 hx)).le, Real.rpow_two, div_eq_mul_inv]
  constructor
  · exact IntegrableOn.congr_fun (Integrable.const_mul
      (integrableOn_Ioi_rpow_of_lt hlt ha) C) hfun measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
      integral_Ioi_rpow_of_lt hlt ha, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    simp [div_eq_mul_inv]

/-- Subtract the lower endpoint value and integrate the excess. -/
noncomputable def remainder (F : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ t in Ioi a, (F t - F a) / t ^ 2

variable {F γ φ W : ℝ → ℝ} {θ r : ℝ}

private theorem remainder_integrable_nonneg (hF : MonotoneOn F (Ici 1))
    (hi : IntegrableOn (fun x => F x / x ^ 2) (Ioi 1)) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t => (F t - F a) / t ^ 2) (Ioi a) ∧ 0 ≤ remainder F a := by
  have hleft := hi.mono_set (Ioi_subset_Ioi ha)
  have hright := (inv_sq_integral (zero_lt_one.trans_le ha) (F a)).1
  refine ⟨(hleft.sub hright).congr_fun (fun t _ => (sub_div _ _ _).symm) measurableSet_Ioi,
    setIntegral_nonneg measurableSet_Ioi (fun x hx => ?_)⟩
  exact div_nonneg (sub_nonneg.2 (hF ha (ha.trans (mem_Ioi.1 hx).le) (mem_Ioi.1 hx).le))
    (sq_nonneg x)

/-- Subtract the two tails on the common ray. The remaining interval
contributes a nonnegative amount. -/
theorem remainder_step (hF : MonotoneOn F (Ici 1))
    (hi : IntegrableOn (fun x => F x / x ^ 2) (Ioi 1))
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (F b - F a) / b ≤ remainder F a - remainder F b := by
  have hb := ha.trans hab
  have hint (x : ℝ) (hx : 1 ≤ x) :
      IntegrableOn (fun t => (F t - F x) / t ^ 2) (Ioi x) := by
    exact (remainder_integrable_nonneg hF hi hx).1
  have hab' := (hint a ha).mono_set (Ioi_subset_Ioi hab)
  calc
    _ = ∫ t in Ioi b, ((F t - F a) / t ^ 2 - (F t - F b) / t ^ 2) := by
      rw [← (inv_sq_integral (zero_lt_one.trans_le hb) (F b - F a)).2]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp only
      rw [← sub_div, sub_sub_sub_cancel_left]
    _ = (∫ t in Ioi b, (F t - F a) / t ^ 2) - remainder F b := by
      exact integral_sub hab' (hint b hb)
    _ ≤ _ := by
      refine sub_le_sub ?_ le_rfl
      refine setIntegral_mono_set (hint a ha) ?_ (Filter.Eventually.of_forall fun _ hx =>
        Ioi_subset_Ioi hab hx)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact div_nonneg (sub_nonneg.2 (hF ha (ha.trans (mem_Ioi.1 hx).le) (mem_Ioi.1 hx).le))
        (sq_nonneg _)

/-- An upper bound uniform in the length and mesh of the partition.
This direction uses no sublinear growth condition. -/
theorem lower_sums_bounded (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hi : IntegrableOn (fun x => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1))
    (hr : 0 < r) {p : ℕ → ℝ} (h0 : p 0 = 1) (hp : Monotone p) (N : ℕ) :
    (∑ i ∈ Finset.range N,
      ((r * φ (p (i+1)) + γ (p (i+1))) - (r * φ (p i) + γ (p i))) /
        Osgood.running γ (p (i+1))) ≤
      (r + 1) * remainder (fun x => (1 + γ x) * (φ x + γ x)) 1 := by
  let F := fun x => (1 + γ x) * (φ x + γ x)
  have hF : MonotoneOn F (Ici 1) := by
    intro x hx y hy hxy
    exact mul_le_mul (add_le_add_right (hγ hx hy hxy) _)
      (add_le_add (hφ hx hy hxy) (hγ hx hy hxy)) (add_nonneg (hφ0 _ hx) (hγ0 _ hx))
        (add_nonneg zero_le_one (hγ0 _ hy))
  have h1 (i : ℕ) : 1 ≤ p i := h0.ge.trans (hp (Nat.zero_le i))
  have steps (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
      (r * φ y + γ y - (r * φ x + γ x)) / Osgood.running γ y ≤
        (r + 1) * (remainder F x - remainder F y) := by
    have hy := hx.trans hxy
    have hdy := sub_nonneg.mpr (hγ hx hy hxy)
    have hpy := sub_nonneg.mpr (hφ hx hy hxy)
    have hdiff : 0 ≤ r * φ y + γ y - (r * φ x + γ x) := by
      linarith only [mul_nonneg hr.le hpy, hdy]
    have hnum : r * φ y + γ y - (r * φ x + γ x) ≤
        (r + 1) * ((φ y + γ y) - (φ x + γ x)) := by
      linarith only [hpy, mul_nonneg hr.le hdy]
    calc
      _ ≤ (r * φ y + γ y - (r * φ x + γ x)) / (y / (1 + γ y)) :=
        div_le_div_of_nonneg_left hdiff (cutoff_pos hγ0 y hy)
          (Osgood.ratio_le_running hγ0 hy le_rfl)
      _ ≤ (r + 1) * ((F y - F x) / y) := by
        rw [div_div_eq_mul_div, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (zero_le_one.trans hy)
        have hmain := mul_le_mul_of_nonneg_right hnum (add_nonneg zero_le_one (hγ0 y hy))
        have hcross := mul_nonneg (add_nonneg hr.le zero_le_one)
          (mul_nonneg hdy (add_nonneg (hφ0 x hx) (hγ0 x hx)))
        dsimp [F]
        linarith only [hmain, hcross]
      _ ≤ _ := mul_le_mul_of_nonneg_left (remainder_step hF hi hx hxy) (by positivity)
  refine le_trans (Finset.sum_le_sum (s := Finset.range N)
    (fun i _ => steps (p i) (p (i+1)) (h1 i) (hp (Nat.le_succ i)))) ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => remainder F (p i)), h0]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (remainder_integrable_nonneg hF hi (h1 N)).2) (by positivity)

/-- Replace the endpoint quotient by the true running maximum on the
half-line where every frequency cut lies. -/
theorem diverges_running (hγ0 : ∀ x ≥ 1, 0 ≤ γ x) (hθ : θ < 1)
    (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hd : Osgood.Diverges W (fun x => x / (1 + γ x))) :
    Osgood.Diverges W (Osgood.running γ) := by
  intro B
  obtain ⟨p, N, h0, hp, hsum⟩ := hd B
  refine ⟨p, N, h0, hp, hsum.trans_le ?_⟩
  apply Finset.sum_le_sum
  intro j _
  have h1 : 1 ≤ p (j+1) := h0.ge.trans (hp (Nat.zero_le (j+1)))
  rw [Osgood.running_eq_of_monotone hγ0 (cutoff_monotone hγ0 hθ hquot) h1]

/-- Exact equivalence, at every radius, for all monotone weights. This
statement includes discontinuous weights and uses unrestricted finite
partitions. -/
theorem diverges_running_iff (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hr : 0 < r) :
    Osgood.Diverges (fun x => r * φ x + γ x) (Osgood.running γ) ↔
      ¬ IntegrableOn (fun x => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1) := by
  constructor
  · intro hd hi
    obtain ⟨p,N,h0,hp,hlt⟩ :=
      hd ((r + 1) * remainder (fun x => (1 + γ x) * (φ x + γ x)) 1)
    exact hlt.not_ge (lower_sums_bounded hγ hγ0 hφ hφ0 hi hr h0 hp N)
  · intro hI
    exact diverges_running hγ0 hθ hquot (diverges hγ hγ0 hθ hquot hφ hφ0 hI hr)

end Damping.Dini
