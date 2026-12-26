module

public import Damping.UniquenessRecenter
public import Kirchhoff.Cascade.Bands

@[expose] public section

/-!
# Finite estimates used by the spectral counterexample

A prefix contains finitely many labels. Its equation runs on an
ordinary bounded physical time interval. Only the terminal value of
its energy needs a lower bound. Every fixed edge has a positive lower
duration, while only the total duration has a uniform upper bound.
-/

noncomputable section
namespace Damping.Clusters.Narrow
open MeasureTheory Set Filter Kirchhoff.Cascade Kirchhoff.Weights.Cluster

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ}
  {c r d : Label → ℝ} {β : ℝ}

structure Prefix (F : Narrow Label U ω γ c r)
    (hβ : β ≤ 1) (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))
    (E δ B : ℝ) (ℓ : ℕ → ℝ) (b : Label → ℝ) (N : ℕ) where
  I : Finset Label
  τ : ℕ → ℝ
  W : ℝ → partialCurves β γ d r I
  start : τ 0 = 0
  step : ∀ j < N, τ j + ℓ j ≤ τ (j+1)
  clock : τ N ≤ B
  arc : OnArc (F.truncatedLaw hβ hd I) β
    (phase (centres β γ d I) (fun i => r i.val) 1) W (Icc 0 (τ N))
  initial : energy (F.truncatedLaw hβ hd I) β 0 (W 0) = E
  terminal : E - δ ≤ energy (F.truncatedLaw hβ hd I) β 0 (W (τ N))
  flat : ∀ i : I, ∃ z : Pair, ∀ q, W 0 i q = z
  passive : ∀ j < N, ∀ t ∈ Ico (τ j) (τ (j+1)), ∀ i : I,
    i.val ∉ activeAt j → ‖W t i‖ ≤ b i.val

namespace Prefix
variable {F : Narrow Label U ω γ c r}
  {hβ : β ≤ 1} {hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i)}
  {E δ B C μ : ℝ} {ℓ L : ℕ → ℝ} {b : Label → ℝ} {N : ℕ}
  (P : F.Prefix hβ hd E δ B ℓ b N)

def initialPair (i : P.I) : Pair := P.W 0 i (origin β γ d r i.val)

theorem time_le (hℓ : ∀ j, 0 < ℓ j) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) :
    P.τ j ≤ P.τ k := by
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero hjk]
  | succ k ih =>
    rcases hjk.eq_or_lt with he|he
    · rw [he]
    exact (ih (by omega) (by omega)).trans
      ((le_add_of_nonneg_right (hℓ k).le).trans (P.step k hk))

theorem time_mem (hℓ : ∀ j, 0 < ℓ j) {j : ℕ} (hj : j ≤ N) :
    P.τ j ∈ Icc 0 (P.τ N) :=
  ⟨P.start ▸ P.time_le hℓ (Nat.zero_le j) hj,P.time_le hℓ hj le_rfl⟩

theorem end_mem (hℓ : ∀ j, 0 < ℓ j) : P.τ N ∈ Icc 0 B :=
  ⟨(P.time_mem hℓ le_rfl).1,P.clock⟩

/-- The start of the estimate may depend on the label. No bound
is imposed on generation zero or the first incoming F label. -/
def Prepared (P : ∀ n, F.Prefix hβ hd E δ B ℓ b (4*(n+1))) (C μ : ℝ) (L : ℕ → ℝ) : Prop :=
  ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ n in atTop, ∀ hi : i ∈ (P n).I,
    let z := (P n).initialPair ⟨i,hi⟩
    z.1 ^ 2 + z.2 ^ 2 ≤ (C * Real.exp (-μ * L (i.1-1))) ^ 2

end Prefix
end Damping.Clusters.Narrow
