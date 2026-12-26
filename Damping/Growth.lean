module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The frequencies and waits of Lemma 3.3

All exponents in the frequency grid are natural numbers. The offset `k`
is a whole number of generations. In particular the estimate on generation
`l` uses a long wait at `l - 1`, so the margin needed is `a ^ (k - 1)`.
-/

noncomputable section

namespace Damping.Waits

open Filter Set

/-- Frequency scale for generation `j`. -/
def freq (R a : ℝ) (j : ℕ) : ℝ := R * a ^ j

/-- Uniform bound for one plus the damping up to frequency `C * freq R a j`. -/
def ups (γ : ℝ → ℝ) (R a C : ℝ) (j : ℕ) : ℝ := 1 + γ (C * freq R a j)

/-- Duration of a short wait in the rescaled clock. -/
def short (γ : ℝ → ℝ) (R a C : ℝ) (j : ℕ) : ℝ :=
  ups γ R a C j + Real.log (freq R a j) ^ 2

/-- Tail amplification. Its second argument will be the strictly positive
auxiliary tail integral from Lemma 3.3. -/
def Phi (φ I : ℝ → ℝ) (x : ℝ) : ℝ := (1 + φ x) / Real.sqrt (I x)

/-- Duration of a long wait in the rescaled clock. -/
def long (γ φ I : ℝ → ℝ) (R a C : ℝ) (k j : ℕ) : ℝ :=
  short γ R a C j + Phi φ I (freq R a (j + k))

variable {R a : ℝ}

theorem freq_succ (R a : ℝ) (j : ℕ) : freq R a (j + 1) = freq R a j * a := by
  simp only [freq, pow_succ, mul_assoc]

theorem freq_add (R a : ℝ) (j k : ℕ) : freq R a (j + k) = freq R a j * a ^ k := by
  simp only [freq, pow_add, mul_assoc]

theorem le_freq (hR : 0 ≤ R) (ha : 1 ≤ a) (j : ℕ) : R ≤ freq R a j :=
  le_mul_of_one_le_right hR (one_le_pow₀ ha)

theorem one_le_freq (hR : 1 ≤ R) (ha : 1 ≤ a) (j : ℕ) : 1 ≤ freq R a j :=
  hR.trans (le_freq (zero_le_one.trans hR) ha j)

theorem freq_pos (hR : 0 < R) (ha : 0 < a) (j : ℕ) : 0 < freq R a j :=
  mul_pos hR (pow_pos ha j)

theorem freq_mono (hR : 0 ≤ R) (ha : 1 ≤ a) : Monotone (freq R a) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha h) hR

theorem exists_shift (ha : 1 < a) (C : ℝ) : ∃ k : ℕ, 1 ≤ k ∧ C ≤ a ^ (k - 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C ha
  exact ⟨n + 1, Nat.succ_pos n, by simpa using hn.le⟩

end Damping.Waits
