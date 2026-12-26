module

public import Damping.SpectralPrefix
public import Damping.UniquenessStopped

@[expose] public section

/-!
# Passing finite estimates to the subsequence used in reconstruction

The active labels are those of a full edge. At the initial time,
labels absent from a finite truncation give exactly zero after padding.
-/

noncomputable section
namespace Damping.Clusters.Narrow.Prefix
open MeasureTheory Set Filter Kirchhoff.Cascade Kirchhoff.Weights.Cluster

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ}
  {c r d : Label → ℝ} {β : ℝ}
  {F : Narrow Label U ω γ c r}
  {hβ : β ≤ 1} {hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i)}
  {E δ B C μ : ℝ} {ℓ L : ℕ → ℝ} {b b' : Label → ℝ}
  (P : ∀ n, F.Prefix hβ hd E δ B ℓ b (4*(n+1)))

theorem eventual_time (hℓ : ∀ j, 0 < ℓ j) (j : ℕ) :
    ∀ᶠ n in atTop, (P n).τ j ∈ Icc 0 ((P n).τ (4*(n+1))) := by
  filter_upwards [eventually_ge_atTop j] with n hn
  exact (P n).time_mem hℓ (by omega)

theorem eventual_gap (hℓ : ∀ j, 0 < ℓ j) (j : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, (P n).τ j + a ≤ (P n).τ (j+1) := by
  refine ⟨ℓ j,hℓ j,?_⟩
  filter_upwards [eventually_ge_atTop j] with n hn
  exact (P n).step j (by omega)

theorem eventual_passive (hb : ∀ i, 3 * b i ≤ b' i) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ t ∈ Ico ((P n).τ j) ((P n).τ (j+1)), ∀ i : (P n).I,
      i.val ∉ activeAt j → 3 * ‖(P n).W t i‖ ≤ b' i.val := by
  filter_upwards [eventually_ge_atTop j] with n hn t ht i hi
  exact (mul_le_mul_of_nonneg_left ((P n).passive j (by omega) t ht i hi)
    (by norm_num : (0:ℝ) ≤ 3)).trans (hb i.val)

theorem Prepared.subsequence (hp : Prepared P C μ L)
    (hs : ∀ n, 0 ≤ (P n).τ (4*(n+1))) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ n in atTop,
      let y := stopped (P (ψ n)).I (P (ψ n)).W (hs (ψ n)) 0
      let z := mark y i
      z.1 ^ 2 + z.2 ^ 2 ≤ (C * Real.exp (-μ * L (i.1-1))) ^ 2 := by
  intro i hi hne
  filter_upwards [hψ.tendsto_atTop.eventually (hp i hi hne)] with n hn
  rw [stopped_eq _ _ _ (left_mem_Icc.mpr (hs _))]
  by_cases hI : i ∈ (P (ψ n)).I
  · have hc : mark (pad (P (ψ n)).I ((P (ψ n)).W 0)) i =
        (P (ψ n)).initialPair ⟨i,hI⟩ := by
      change pad (P (ψ n)).I ((P (ψ n)).W 0) i (origin β γ d r i) = _
      rw [pad_in _ _ _ hI]
      rfl
    simpa only [hc] using hn hI
  · have hc : mark (pad (P (ψ n)).I ((P (ψ n)).W 0)) i = 0 := by
      change pad (P (ψ n)).I ((P (ψ n)).W 0) i (origin β γ d r i) = _
      rw [pad_out _ _ _ hI]
      rfl
    simp only [hc,Prod.fst_zero,Prod.snd_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact sq_nonneg _

end Damping.Clusters.Narrow.Prefix
