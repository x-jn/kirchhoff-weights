module

public import Damping.StringDefs
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Energy carried by a finite frequency block

This file works with the actual real sine coefficients of the string.
The weight for order b is n^(4b), since the eigenvalues of A are n².
-/

noncomputable section
namespace Damping.Terminal

open Set Filter Damping.String
open scoped Topology

/-- The energy-space squared density in the sine basis. -/
def mass (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * u n)^2 + (v n)^2

theorem mass_nonneg (u v : ℕ → ℝ) (n : ℕ) : 0 ≤ mass u v n :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem mass_delta (u v U V : ℕ → ℝ) (n : ℕ) :
    mass u v n ≤ 2 * mass U V n + 2 * mass (u - U) (v - V) n := by
  simp only [mass, Pi.sub_apply]
  linarith only [sq_nonneg ((n : ℝ) * u n - 2 * ((n : ℝ) * U n)),
    sq_nonneg (v n - 2 * V n)]

theorem mass_block_delta (u v U V : ℕ → ℝ) (A : Finset ℕ)
    (hd : Summable (mass (u - U) (v - V))) :
    ∑ n ∈ A, mass u v n ≤ 2 * ∑ n ∈ A, mass U V n +
      2 * ∑' n, mass (u - U) (v - V) n := by
  calc
    _ ≤ ∑ n ∈ A, (2 * mass U V n + 2 * mass (u - U) (v - V) n) :=
      Finset.sum_le_sum (fun n _ => mass_delta u v U V n)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hd.sum_le_tsum A (fun n _ => mass_nonneg _ _ n)) (by norm_num))

/-- Uniformly small tails on arbitrary finite subsets above a high cutoff. -/
theorem block_small {U V : ℕ → ℝ} (hs : Summable (mass U V))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ A : Finset ℕ, (∀ n ∈ A, K ≤ n) → (∑ n ∈ A, mass U V n) < ε := by
  let S := ∑' n, mass U V n
  have hnear : S - ε < S := sub_lt_self _ hε
  obtain ⟨K, hK⟩ := (hs.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hnear)).exists
  refine ⟨K, fun A hA => ?_⟩
  have hdis : Disjoint (Finset.range K) A := Finset.disjoint_left.mpr
    fun n hn h => (Finset.mem_range.mp hn).not_ge (hA n h)
  have hle := hs.sum_le_tsum (Finset.range K ∪ A) (fun n _ => mass_nonneg _ _ n)
  rw [Finset.sum_union hdis] at hle
  change S - ε < ∑ n ∈ Finset.range K, mass U V n at hK
  change _ ≤ S at hle
  linarith only [hle, hK]

theorem higherTerm_nonneg (u v : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    0 ≤ higherTerm b u v n :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mass_nonneg _ _ _)

theorem higherEnergy_ge_block {u v : ℕ → ℝ} {b s c : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hsum : Summable (higherTerm b u v))
    (A : Finset ℕ) (hfreq : ∀ n ∈ A, s ≤ (n : ℝ))
    (hmass : c ≤ ∑ n ∈ A, mass u v n) :
    s ^ (4 * b) * c ≤ HigherEnergy b u v := by
  calc
    _ ≤ s ^ (4 * b) * ∑ n ∈ A, mass u v n :=
      mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hs _)
    _ ≤ ∑ n ∈ A, higherTerm b u v n := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hs (hfreq n hn) (by positivity)) (mass_nonneg u v n))
    _ ≤ HigherEnergy b u v :=
      hsum.sum_le_tsum A (fun n _ => higherTerm_nonneg _ _ _ n)

/-- Strong convergence in the energy seminorm on the sine coefficients.
Every infinite sum used for a distance is eventually finite. -/
def StrongLimit (T : ℝ) (u v : ℝ → ℕ → ℝ) (U V : ℕ → ℝ) : Prop :=
  Summable (mass U V) ∧
  (∀ᶠ t in 𝓝[<] T, Summable (mass (u t - U) (v t - V))) ∧
  Tendsto (fun t => ∑' n, mass (u t - U) (v t - V) n) (𝓝[<] T) (𝓝 0)

theorem strongLimit_uniform_tail {T : ℝ} {u v : ℝ → ℕ → ℝ} {U V : ℕ → ℝ}
    (h : StrongLimit T u v U V) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ t in 𝓝[<] T, ∀ A : Finset ℕ,
      (∀ n ∈ A, K ≤ n) → (∑ n ∈ A, mass (u t) (v t) n) < ε := by
  have hq : 0 < ε / 4 := by positivity
  obtain ⟨K, hK⟩ := block_small h.1 hq
  refine ⟨K, ?_⟩
  filter_upwards [h.2.1, h.2.2.eventually (gt_mem_nhds hq)] with t hs hd
  intro A hA
  change (∑' n, mass (u t - U) (v t - V) n) < ε / 4 at hd
  linarith only [mass_block_delta (u t) (v t) U V A hs, hK A hA, hd]

end Damping.Terminal
