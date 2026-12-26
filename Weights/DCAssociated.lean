module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The associated function of a Denjoy–Carleman sequence

The index zero contributes zero when the sequence is normalized.
Root growth alone ensures that the supremum is finite at each positive
argument, including all dilations needed in the Fourier estimates.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter

/-- The associated function, used at positive arguments. -/
def psi (M : ℕ → ℝ) (t : ℝ) : ℝ := ⨆ k : ℕ, Real.log (t^k / M k)

variable {M : ℕ → ℝ} {t C : ℝ}

/-- Every term past a finite cutoff is nonpositive. -/
theorem eventually_log_nonpos (hp : ∀ k, 0 < M k)
    (hg : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop)
    (ht : 0 < t) :
    ∀ᶠ k in atTop, Real.log (t^k / M k) ≤ 0 := by
  filter_upwards [hg.eventually (eventually_ge_atTop t), eventually_gt_atTop 0] with k hk hk₀
  have he := pow_le_pow_left₀ ht.le hk k
  rw [one_div, Real.rpow_inv_natCast_pow (hp k).le hk₀.ne'] at he
  exact Real.log_nonpos (div_nonneg (pow_nonneg ht.le k) (hp k).le)
    ((div_le_one (hp k)).mpr he)

theorem psi_bddAbove (hp : ∀ k, 0 < M k)
    (hg : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop)
    (ht : 0 < t) :
    BddAbove (range (fun k : ℕ => Real.log (t^k / M k))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_log_nonpos hp hg ht)
  obtain ⟨b,hb⟩ := ((finite_Iio N).image (fun k : ℕ => Real.log (t^k / M k))).bddAbove
  refine ⟨max 0 b, ?_⟩
  rintro _ ⟨k,rfl⟩
  rcases le_or_gt N k with hk | hk
  · exact (hN k hk).trans (le_max_left _ _)
  · exact (hb ⟨k,hk,rfl⟩).trans (le_max_right _ _)

theorem log_le_psi (hp : ∀ k, 0 < M k)
    (hg : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop)
    (ht : 0 < t) (k : ℕ) :
    Real.log (t^k / M k) ≤ psi M t :=
  le_ciSup (psi_bddAbove hp hg ht) k

theorem psi_le (h : ∀ k : ℕ, Real.log (t^k / M k) ≤ C) : psi M t ≤ C :=
  ciSup_le h

theorem psi_nonneg (h0 : M 0 = 1) (hp : ∀ k, 0 < M k)
    (hg : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop)
    (ht : 0 < t) : 0 ≤ psi M t := by
  simpa [h0] using log_le_psi hp hg ht 0

theorem psi_monotoneOn (hp : ∀ k, 0 < M k)
    (hg : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop) :
    MonotoneOn (psi M) (Ioi 0) := by
  intro x hx y hy hxy
  refine psi_le (fun k => le_trans ?_ (log_le_psi hp hg hy k))
  exact Real.log_le_log (div_pos (pow_pos hx k) (hp k))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hx) hxy k) (hp k).le)

/-- In particular, a single constant can absorb finitely many low frequencies
uniformly in the order of differentiation. -/
theorem pow_le_exp_psi_mul (hp : ∀ k, 0 < M k)
    (hg : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop)
    (ht : 0 < t) (k : ℕ) : t^k ≤ Real.exp (psi M t) * M k := by
  exact (div_le_iff₀ (hp k)).mp
    ((Real.log_le_iff_le_exp (div_pos (pow_pos ht k) (hp k))).mp (log_le_psi hp hg ht k))

end Kirchhoff.Weights
