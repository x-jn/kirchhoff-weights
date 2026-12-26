module

public import Weights.Global
public import Weights.DCAssociatedCriterion
public import Weights.DCDiagonal
public import Weights.DCFourier

@[expose] public section

/-! # The Denjoy–Carleman implications for the string -/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter
open scoped Topology

variable {M : ℕ → ℝ} {f g : ℝ → ℝ}

/-- No regularity hypothesis on the ratios beyond log convexity. -/
theorem dc_global (hM : DCSequence M) (hq : QuasiAnalytic M)
    (hf : Roumieu M f) (hg : Roumieu M g) : GlobalString f g := by
  obtain ⟨B,hB,hd⟩ := dc_initial_energy hM hf hg
  exact global_of_divergent (hM.isWeight_psi_div hB)
    ((hM.quasiAnalytic_iff_psi_div hB).mp hq) ⟨1,zero_lt_one,hd⟩

def BeurlingBreakdown (M : ℕ → ℝ) : Prop :=
  ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ), 0 < T ∧
    Beurling M f ∧ Beurling M g ∧ SmoothSolution u T f g ∧
    (∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q → InDomain q (u t) ∧ InDomain q (velocity u t)) ∧
    NoStrongTrace u T ∧ ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1/2+σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop

/-- Reduction of the Beurling conclusion to the singular direction of
the string theorem. Only one invocation of that direction is used. -/
theorem dc_breakdown_of_finite (hb : FiniteDirection)
    (hM : DCSequence M) (hn : ¬ QuasiAnalytic M) : BeurlingBreakdown M := by
  have hs := not_not.mp (mt hM.quasiAnalytic_iff_not_summable.mpr hn)
  obtain ⟨φ,hp,hm,hi,hdom⟩ := dc_diagonal hM hs
  obtain ⟨T,f,g,u,hT,hdata,hsol,hpow,_,htrace,hblow⟩ := hb φ ⟨hp,hm⟩ hi
  obtain ⟨hf,hg⟩ := dc_beurling_of_allData hM hT hsol hdata hdom
  exact ⟨T,f,g,u,hT,hf,hg,hsol,hpow,htrace,hblow⟩

end Kirchhoff.Weights
