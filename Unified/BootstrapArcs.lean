module

public import Unified.InverseIdealOutput
public import Unified.ArcData

@[expose] public section

/-!
# Simultaneous arc and cut neighborhoods

The constant for the pure physical estimate is fixed before choosing
the chart radius. Any smaller positive radius still works for the
active comparison and the identification of the frozen return time.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Factors Cascade.MarkTemplates Set

variable {p : ℕ} [NeZero p] {a f g β E δ₀ D μ H d ν m l K : ℝ}
    {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {P : CutAssembly.System a f g β E y T₀} {b : Values p}
    {hf : ∀ u, (P u).b.frame = CutFrame.frame u}

theorem uniform_arcs
    (hc : CutAssembly.selectedFamily P B δ₀ D μ b hf)
    (hβ : β < H) (hE : 0 ≤ E) (hEH : E < H)
    (hm : 0 < m) (hν : 0 < ν) (hd : 0 < d) (hl : 0 < l) (hK : 1 ≤ K) (T : ℝ) :
    ∃ C ≥ 1, ∃ ρ > (0:ℝ), Sources P b hf ρ ∧ ∃ ψ₀ > (0:ℝ),
      ∀ ψ ∈ Ioc 0 ψ₀, Arc.Uniform β E H T m ν d l K C ψ ∧ (β+3)*ψ ≤ ρ := by
  obtain ⟨C,hC,ψ₁,h₁,huni⟩ := Arc.uniform T hβ hE hEH hm hν hd hl hK
  obtain ⟨ρ,hρ,hsrc⟩ := selected_sources hc
  have hb : 0 < max 1 (β+3) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨C,hC,ρ,hρ,hsrc,min ψ₁ (ρ / max 1 (β+3)),lt_min h₁ (div_pos hρ hb),?_⟩
  intro ψ hψ
  obtain ⟨hu,hv⟩ := le_min_iff.mp hψ.2
  refine ⟨huni ψ ⟨hψ.1,hu⟩,?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_right ..) hψ.1.le).trans
    ((le_div_iff₀' hb).mp hv)

end Kirchhoff.Unified.Stage.Restore.Clock
