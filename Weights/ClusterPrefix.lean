module

public import Weights.ClusterPassive
public import Weights.ClusterGrouping
public import Damping.SpectralPrefix

@[expose] public section

/-!
# The finite physical prefix of a matched candidate

The output has the precise probability measures supplied by the
spectral representation. The initial-pair identity transports any
estimate on the central seed to the prepared-data condition.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Filter Kirchhoff.Cascade Damping.Clusters Damping.Clusters.Narrow
open Damping.Arcs (factor)

variable {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ}
  {c r d : Label → ℝ} {β : ℝ}
  {F : Narrow Label U ω γ c r} {hβ : β ≤ 1}
  {hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i)}
  {N : ℕ} {ρ ℓ θ : ℕ → ℝ} {χ : ℕ → ℕ} {B C H T E δ τ : ℝ} {e b : Label → ℝ}
  {K : Finset Label} {L : ℕ → K → ℝ} {low : ℕ → K}
  {w : Candidate (centres β γ d K) (fun i => r i.val)}
  {hb : 0 ≤ β} {hT : 0 ≤ T}
  {hp : ∀ i, dissipative (F.truncatedLaw hβ hd K)
    (phase (centres β γ d K) (fun j => r j.val) (ρ i))}

theorem prefix_of_agreement (u : w.Agreement hb hp hT low θ (χ N))
    (s : w.Scale (ν := F.truncatedLaw hβ hd K) (β := β) (T := T) (ρ := ρ) low θ (χ N) B C)
    (m : w.Window (ν := F.truncatedLaw hβ hd K) (β := β) (T := T) (ρ := ρ) low (χ N) H L)
    (hN : 0 < N) (hχ : StrictMono χ) (hχ0 : χ 0 = 0)
    (hB : β + H + 1 ≤ B)
    (hℓ : ∀ i < N, ℓ i ≤ ρ (χ i) * w.duration hb hp hT low θ (χ i))
    (hE : w.value 0 = E) (hf : E - δ ≤ w.value (χ N))
    (hl : ∀ m < N, ∀ i, χ m ≤ i → i < χ (m+1) → (low i).val ∈ activeAt m)
    (hz : ∀ m < N, ∀ i, χ m ≤ i → i < χ (m+1) →
      ∀ j : K, j.val ∉ activeAt m → ‖w.base i j‖ ≤ e j.val)
    (he : ∀ j : K, tolerance (r j.val) ≤ e j.val)
    (hbound : ∀ j : K, (factor (Damping.Arcs.ceiling H) T + 1) * e j.val ≤ b j.val) :
    ∃ P : F.Prefix hβ hd E δ 1 ℓ b N, P.I = K ∧
      ∀ i (hi : i ∈ P.I) (hk : i ∈ K),
        P.initialPair ⟨i,hi⟩ = w.seed (F.truncatedLaw hβ hd K) β low θ ⟨i,hk⟩ := by
  obtain ⟨W,hw,ht,h0,hv,hy⟩ := u.physical (by simpa only [hχ0] using hχ hN) s.unit
  let t₀ (i : ℕ) := w.times hb hp hT low θ (χ i)
  have ht₀ : t₀ 0 = 0 := by simp [t₀,hχ0]
  have hpass (m₀ : ℕ) (hm : m₀ < N) (t : ℝ) (hu : t ∈ Ico (t₀ m₀) (t₀ (m₀+1)))
      (j : K) (hj : j.val ∉ activeAt m₀) : ‖W t j‖ ≤ b j.val := by
    obtain ⟨i,him,him',hit⟩ := locate_flight (τ := w.times hb hp hT low θ)
      (hχ.monotone (Nat.le_succ m₀)) hu
    have hi := him'.trans_le (hχ.monotone hm)
    have hq := Ico_subset_Icc_self hit
    have hl' : j ≠ low i := by
      intro h
      exact hj (h.symm ▸ hl m₀ hm i him him')
    have hd' : 0 ≤ (centres β γ d K j).2 := by
      have hpos := (zero_le_one.trans (F.windows.positive j.val)).trans (hd j.val).1
      exact mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg β)) (F.regular.2.1 _ hpos)
    rw [ht i hi t hq]
    exact (u.passive s m hB hi (u.local_time s.unit hi hq) hl' hd'
      (hz m₀ hm i him him' j hj) (he j)).trans (hbound j)
  let P : F.Prefix hβ hd E δ 1 ℓ b N :=
    ⟨K,t₀,W,ht₀,fun i hi => u.whole_step s.unit hχ hi (hℓ i hi),s.clock hb hp hT,
      hw,hv.trans hE,hf.trans_eq hy.symm,fun j => ⟨_,h0 j⟩,hpass⟩
  refine ⟨P,rfl,?_⟩
  intro i hi hk
  exact h0 ⟨i,hk⟩ (origin β γ d r i)

theorem prepared_of_seed {A a : ℝ} {R : ℕ → ℝ}
    {P : ∀ n, F.Prefix hβ hd E δ τ ℓ b (4*(n+1))}
    {J : ℕ → Finset Label} {z : ∀ n, J n → Pair}
    (hI : ∀ n, (P n).I = J n)
    (h0 : ∀ n i (hi : i ∈ (P n).I) (hk : i ∈ J n),
      (P n).initialPair ⟨i,hi⟩ = z n ⟨i,hk⟩)
    (hs : ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ n in atTop, ∀ hi : i ∈ J n,
      (z n ⟨i,hi⟩).1 ^ 2 + (z n ⟨i,hi⟩).2 ^ 2 ≤ (A * Real.exp (-a * R (i.1-1))) ^ 2) :
    Prefix.Prepared P A a R := by
  intro i hi hi'
  filter_upwards [hs i hi hi'] with n hn
  intro hk
  have hk' : i ∈ J n := hI n ▸ hk
  simpa only [h0 n i hk hk'] using hn hk'

end Kirchhoff.Weights.Cluster
