module

public import Weights.FactorsUniform

@[expose] public section

/-!
# A robust lower bound on the expanding multiplier

The same rate works for every width, period and factor selection,
and for both time units at the long marks.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Cascade.MarkTemplates
open Set Filter Topology

variable {a f g lo hi β E : ℝ} {y : Key → Pair} {T : Key → ℝ} {V : Set Key}
  {P : CutAssembly.System a f g β E y T}

theorem trace_rate {t μ : ℝ} (hμ : 0 < μ) (h : Real.exp (4*μ) + 1 + μ < |t|)
    {t' : ℝ} (ht : |t' - t| ≤ μ) :
    2 < |t'| ∧ ∀ b : ℝ, 1 ≤ |b| → b+b⁻¹ = t' → Real.exp (4*μ) < |b| := by
  have hb : Real.exp (4*μ) + 1 < |t'| := by
    have hu := abs_sub_abs_le_abs_sub t t'
    rw [abs_sub_comm] at ht
    linarith
  constructor
  · linarith [Real.one_le_exp (show 0 ≤ 4*μ by positivity)]
  intro b h1 he
  have hi : |b⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ h1
  rw [← he] at hb
  linarith [abs_add_le b b⁻¹]

theorem CutBox.uniform_preparation (B : CutBox P V lo hi)
    (ha : 0 < a) (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hpos : ∀ k ∈ V, 0 < T k) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, ∀ (p : ℕ) [NeZero p] (K : ℕ) (z : Param p),
      Chosen (piecesOf P) a f g lo hi K z →
      let r := itinerary P (factors z)
      ∀ i m, preparationMark i m →
        (∀ t : ℝ, |t - Elliptic.tr (r.U i m)| ≤ μ →
          2 < |t| ∧ ∀ b : ℝ, 1 ≤ |b| → b+b⁻¹ = t → Real.exp (4*μ) < |b|) ∧
        (∀ s, s/2 ∈ bands K i → halfMark s = m → Real.exp (4*μ) < |r.multiplier i s|) := by
  have hpos' : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ := eventually_mem_nhdsWithin
  filter_upwards [hpos', (B.uniform_margin ha hy hT hpos).filter_mono nhdsWithin_le_nhds]
    with μ hμ hm p hp K z H r i m h
  have hb {t : ℝ} (ht : |t - Elliptic.tr (r.U i m)| ≤ μ) :=
    trace_rate hμ (hm p K z H i m h) ht
  refine ⟨fun _ ht => hb ht, ?_⟩
  intro s hs he
  have ht : |Elliptic.tr (r.U i (halfMark s)) - Elliptic.tr (r.U i m)| ≤ μ := by
    rw [he,sub_self,abs_zero]
    exact hμ.le
  have hh := ((prepared H).returns i s hs).fits.hyp (hb ht).1
  exact (hb ht).2 _ hh.large.le hh.trace

end Kirchhoff.Weights.Coupled
