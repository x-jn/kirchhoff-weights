module

public import Damping.UniquenessApproximation
public import Damping.UniquenessEdges
public import Damping.UniquenessLoss
public import Damping.SpectralPhysical

@[expose] public section

/-!
# From finite packet estimates to the limiting trajectory

The inputs refer to the approximants in energy coordinates x = ωu
and z = u'. No common cutoff in the approximation index is required
over all limiting times. Both the permissible loss and the summable
passive majorant may depend on the chosen initial frequency scale.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Clusters Damping.Energy

variable {H Y ι α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [Countable ι] [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {S : Windows ι F ω}
  {l : Filter α} [l.NeBot] {β T E δ : ℝ} {τ p : ℕ → ℝ} {τN : α → ℕ → ℝ}
  {A : ℕ → Finset ι} {b : ι → ℝ} {x z : ℝ → S.Profile} {X Z : α → ℝ → S.Profile}

theorem finite_window_bounds
    (hx : S.Rapid (Ico 0 T) x) (hz : S.Rapid (Ico 0 T) z)
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hN₀ : ∀ᶠ n in l, τN n 0 = 0) (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j)))
    (hX : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => X n t i) l (𝓝 (x t i)))
    (hZ : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => Z n t i) l (𝓝 (z t i)))
    (hinit : ∀ᶠ n in l, packetEnergy S β (X n 0) (Z n 0) = E)
    (hret : ∀ j, ∀ᶠ n in l, ∀ t ∈ Icc 0 (τN n j),
      E - δ ≤ packetEnergy S β (X n t) (Z n t))
    (hfreq : ∀ j, ∀ i ∈ A j, p j ≤ S.lo i)
    (hb₀ : ∀ i, 0 ≤ b i) (hb : Summable b)
    (hsmall : 2 * (∑' i, b i) ^ 2 ≤ retained E β / 2)
    (hpass : ∀ j, ∀ᶠ n in l, ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j,
      ‖X n t i‖ ≤ b i ∧ ‖Z n t i‖ ≤ b i) :
    let u := fun t => S.coord (S.unweight (x t))
    let v := fun t => S.coord (z t)
    total ν ω (fun r => β+r) (u 0) (v 0) = E ∧
    (∀ t ∈ Ico 0 T, E - δ ≤ total ν ω (fun r => β+r) (u t) (v t)) ∧
    ∃ ε : ι → ℝ, (∀ i, 0 ≤ ε i) ∧ Summable ε ∧ (∑' i, ε i) ≤ retained E β / 2 ∧
      ∀ j, ∀ t ∈ Ico (τ j) (τ (j+1)), ∀ i,
        p j ≤ S.lo i ∨ ‖x t i‖ ^ 2 + ‖z t i‖ ^ 2 ≤ ε i := by
  have hT : 0 < T := h₀ ▸ hτ.gt_of_tendsto hlim 0
  have hdom := majorant_of_prefix (V := fun i => C(↥(S.cell i), ℝ)) hlim hN₀ hN hX hZ hb hpass
  have hX' : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => X n t i) l
      (𝓝 (S.weighted (1/2) (S.unweight (x t)) i)) := by
    simpa only [S.weighted_half_unweight] using hX
  have hdrop (t : ℝ) (ht : t ∈ Ico 0 T) :
      ∀ᶠ n in l, E - δ ≤ packetEnergy S β (X n t) (Z n t) :=
    prefix_eventual hlim hN hret ht
  obtain ⟨hinit',hret'⟩ := retention_of_packets (X := X) (Z := Z)
    hx.unweight hz hT hX' hZ hdom hinit hdrop
  let M := ∑' i, b i
  have hM : 0 ≤ M := tsum_nonneg hb₀
  refine ⟨hinit',hret',fun i => (2*M) * b i,
    fun i => mul_nonneg (by positivity) (hb₀ i), hb.mul_left _, ?_, ?_⟩
  · unfold M
    rw [tsum_mul_left, mul_assoc, ← sq]
    exact hsmall
  · intro j t ht i
    by_cases hi : i ∈ A j
    · exact Or.inl (hfreq j i hi)
    obtain ⟨hx',hz'⟩ := passive_limit (V := fun i => C(↥(S.cell i), ℝ))
      hτ h₀ hlim hN hX hZ hx.cont hz.cont hpass j t ht i hi
    have hbi : b i ≤ M := hb.le_tsum i (fun i _ => hb₀ i)
    right
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hx' 2,
      pow_le_pow_left₀ (norm_nonneg _) hz' 2, mul_le_mul_of_nonneg_right hbi (hb₀ i)]

end Damping.SpectralTail
