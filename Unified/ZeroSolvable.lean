module

public import Unified.Criterion
public import Unified.ZeroEnergy
public import Unified.ZeroReverse
public import Weights.GlobalLimitSmooth
public import Damping.GlueMaximal
public import Damping.PowersReductions

@[expose] public section

/-!
# The full spectral positive case at zero damping

The selected global representative agrees with every solution on every
common forward interval. The argument passes through the undamped
Galerkin theorem, independently of the positive theorem with damping.
-/

noncomputable section
namespace Kirchhoff.Threshold.Zero

open Weights Set MeasureTheory

variable {φ f g : ℝ → ℝ}

theorem global_iff_solvable (hf : MemLp f 2 stringMeasure) (hg : MemLp g 2 stringMeasure) :
    GlobalString f g ↔
      Damping.GloballySolvable Measure.count (fun n : ℕ => (n : ℝ)) (fun _ => 0)
        (fun s => 1+s) (data f) (data g) := by
  rw [global_iff_count hf hg]
  constructor
  · rintro ⟨a,b,hs⟩
    exact hs.globallySolvable (measurable_of_countable _) Nat.cast_nonneg
      (fun _ => le_rfl) Damping.Powers.string_law
  · rintro ⟨a,b,hs,_⟩
    exact ⟨a,b,hs⟩

theorem globallySolvable (hw : IsWeight φ) (hd : ¬ FiniteWeight φ)
    (hfg : ∃ r > 0, InitialEnergy φ r f g) :
    Damping.GloballySolvable Measure.count (fun n : ℕ => (n : ℝ)) (fun _ => 0)
      (fun s => 1+s) (data f) (data g) := by
  obtain ⟨r,hr,h⟩ := hfg
  exact (global_iff_solvable h.1 h.2.1).mp (global_of_divergent hw hd ⟨r,hr,h⟩)

theorem positive (hf : MemLp f 2 stringMeasure) (hg : MemLp g 2 stringMeasure) :
    Damping.PositiveCase Measure.count (fun n : ℕ => (n : ℝ)) (fun _ => 0) φ
      (fun s => 1+s) (data f) (data g) := by
  rintro _ hw hdiv _ _ _ _ ⟨r,hr,hd⟩
  rw [converges_iff_profile,profile_zero] at hdiv
  exact globallySolvable (weight_iff.mp hw) hdiv ⟨r,hr,initialEnergy_iff.mpr ⟨hf,hg,hd⟩⟩

/-- The universal assertion with the exact 3,1 powers of the two data. -/
theorem solvable_iff_divergent_of_finiteDirection (hb : FiniteDirection) (hw : IsWeight φ) :
    (∀ f g, (∃ r > 0, InitialEnergy φ r f g) →
      Damping.GloballySolvable Measure.count (fun n : ℕ => (n : ℝ)) (fun _ => 0)
        (fun s => 1+s) (data f) (data g)) ↔ Kirchhoff.Threshold.integral (fun _ => 0) φ = ⊤ := by
  rw [zero_formula,zero_top_iff hw]
  refine ⟨fun h => (global_iff_divergent_of_finiteDirection hb hw).mp ?_,
    fun hd _ _ => globallySolvable hw hd⟩
  rintro f g ⟨r,hr,hfg⟩
  exact (global_iff_solvable hfg.1 hfg.2.1).mpr (h f g ⟨r,hr,hfg⟩)

end Kirchhoff.Threshold.Zero

