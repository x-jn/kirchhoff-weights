module

public import Damping.ClustersHistory
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# One-arc bounds for the full transfer and its mixed difference

The variable is the fraction of a step in [0,1]. Duration is part of
the generator. Thus two arcs of unequal duration can be compared on
one fixed domain. No differentiation with respect to frequency is used.
-/

noncomputable section

namespace Damping.Clusters
open Set Real Filter

variable {R : Type*} [NormedRing R] [NormedSpace ℝ R]

/-- The fundamental matrix on the unit parameter interval. -/
def IsFlow (B X : ℝ → R) : Prop :=
  X 0 = 1 ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt X (B t * X t) (Icc 0 1) t

private theorem exp_loss (K : ℝ) : exp K - 1 ≤ K * exp K := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-K)) (Real.exp_pos K).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith

private theorem gronwall_one {δ K ε : ℝ} (hK : 0 ≤ K) (he : 0 ≤ ε) :
    gronwallBound δ K ε 1 ≤ exp K * (δ + ε) := by
  rcases hK.eq_or_lt with h|h
  · subst K
    simp [gronwallBound]
  · simp only [gronwallBound_of_K_ne_0 h.ne', mul_one]
    have hh := mul_le_mul_of_nonneg_left (exp_loss K) (div_nonneg he h.le)
    rw [← mul_assoc, div_mul_cancel₀ _ h.ne'] at hh
    linarith

private theorem unit_bound {f f' : ℝ → R} {δ K ε : ℝ} (hK : 0 ≤ K) (he : 0 ≤ ε)
    (hi : ‖f 0‖ ≤ δ)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖f' t‖ ≤ K * ‖f t‖ + ε)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖f t‖ ≤ exp K * (δ + ε) := by
  have hc : ContinuousOn f (Icc 0 1) := fun x hx => (hd _ hx).continuousWithinAt
  have hr : ∀ x ∈ Ico (0:ℝ) 1, HasDerivWithinAt f (f' x) (Ici x) x := by
    intro x hx
    exact (hd _ (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hr hi
    (fun _ hx => hb _ (Ico_subset_Icc_self hx)) t ht
  rw [sub_zero] at h
  exact (h.trans (gronwallBound_mono ((norm_nonneg _).trans hi) he hK ht.2)).trans
    (gronwall_one hK he)

variable [NormOneClass R]
variable {B C D F X Y U V : ℝ → R} {K a d m t : ℝ}

theorem IsFlow.bound (hX : IsFlow B X) (hK : 0 ≤ K)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖B s‖ ≤ K) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖X t‖ ≤ exp K := by
  have hi : ‖X 0‖ ≤ 1 := by rw [hX.1, norm_one]
  have h := unit_bound (f := X) (f' := fun s => B s * X s) hK le_rfl hi hX.2
    (fun s hs => by
      simpa only [add_zero] using norm_mul_le_of_le (hb s hs) (le_refl ‖X s‖)) ht
  simpa using h

/-- One change of frequency or of the underlying path. -/
theorem IsFlow.sub_bound (hX : IsFlow B X) (hY : IsFlow C Y)
    (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖B s‖ ≤ K) (hc : ∀ s ∈ Icc (0:ℝ) 1, ‖C s‖ ≤ K)
    (hbc : ∀ s ∈ Icc (0:ℝ) 1, ‖B s - C s‖ ≤ a) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖X t - Y t‖ ≤ exp (2*K) * a := by
  have hi : ‖X 0 - Y 0‖ ≤ 0 := by simp [hX.1, hY.1]
  have h := unit_bound (f := fun s => X s - Y s)
    (f' := fun s => B s * X s - C s * Y s) hK (mul_nonneg ha (exp_pos K).le) hi
    (fun s hs => (hX.2 _ hs).sub (hY.2 _ hs))
    (fun s hs => by
      rw [show B s * X s - C s * Y s = B s * (X s - Y s) + (B s - C s) * Y s
        by noncomm_ring]
      exact norm_add_le_of_le (norm_mul_le_of_le (hb s hs) le_rfl)
        (norm_mul_le_of_le (hbc s hs) (hY.bound hK hc hs))) ht
  refine h.trans_eq ?_
  rw [two_mul, exp_add]
  ring

/-- Mixed estimate. Here a bounds frequency variation, d controls path variation,
and m bounds the mixed difference of the generators. -/
theorem IsFlow.mixed_bound (hX : IsFlow B X) (hY : IsFlow C Y)
    (hU : IsFlow D U) (hV : IsFlow F V)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖B s‖ ≤ K) (hc : ∀ s ∈ Icc (0:ℝ) 1, ‖C s‖ ≤ K)
    (hj : ∀ s ∈ Icc (0:ℝ) 1, ‖D s‖ ≤ K) (hf : ∀ s ∈ Icc (0:ℝ) 1, ‖F s‖ ≤ K)
    (hbc : ∀ s ∈ Icc (0:ℝ) 1, ‖B s - C s‖ ≤ a)
    (hdf : ∀ s ∈ Icc (0:ℝ) 1, ‖D s - F s‖ ≤ a)
    (hbd : ∀ s ∈ Icc (0:ℝ) 1, ‖B s - D s‖ ≤ d)
    (hcf : ∀ s ∈ Icc (0:ℝ) 1, ‖C s - F s‖ ≤ d)
    (hmix : ∀ s ∈ Icc (0:ℝ) 1, ‖B s - C s - (D s - F s)‖ ≤ m)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖X t - Y t - (U t - V t)‖ ≤ exp (3*K) * (m + 2*a*d) := by
  have hi : ‖X 0 - Y 0 - (U 0 - V 0)‖ ≤ 0 := by simp [hX.1, hY.1, hU.1, hV.1]
  have h := unit_bound (f := fun s => X s - Y s - (U s - V s))
    (f' := fun s => B s * X s - C s * Y s - (D s * U s - F s * V s)) hK
    (show 0 ≤ exp (2*K) * (m + 2*a*d) by positivity) hi
    (fun s hs => ((hX.2 _ hs).sub (hY.2 _ hs)).sub ((hU.2 _ hs).sub (hV.2 _ hs)))
    (fun s hs => by
      have hfv := (hV.bound hK hf hs).trans (exp_le_exp.mpr (by linarith : K ≤ 2*K))
      have hcf' := hY.sub_bound hV hK hd hc hf hcf hs
      have hdf' := hU.sub_bound hV hK ha hj hf hdf hs
      rw [mixed_mul]
      exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
        (norm_mul_le_of_le (hb s hs) (le_refl ‖X s - Y s - (U s - V s)‖))
        (norm_mul_le_of_le (hbc s hs) hcf')) (norm_mul_le_of_le (hbd s hs) hdf'))
        (norm_mul_le_of_le (hmix s hs) hfv)).trans_eq (by ring)) ht
  exact h.trans_eq (by rw [zero_add, ← mul_assoc, ← exp_add, show K + 2*K = 3*K by ring])

end Damping.Clusters
