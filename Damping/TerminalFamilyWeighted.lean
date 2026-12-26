module

public import Damping.TerminalFamily
public import Damping.TerminalFamilyWeights

@[expose] public section

/-!
# The sparse data test after selecting a single string solution

The same pair simultaneously satisfies every admissible weight test
compatible with this row of long waits.
-/

noncomputable section
namespace Damping.Terminal.FamilySolution

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Unified.Stage Damping.String Filter Set
open scoped Topology

variable {R a L A μ C T c : ℝ} {ω : Label → ℕ} {V S H : ℕ → ℝ}
    {g φ I : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

theorem weighted (h : FamilySolution ω R a L A μ C H g T c u)
    (hs : Schedule a R V S H) (hμ : 0 < μ)
    (hI : Tendsto I atTop (𝓝 0))
    (hφ : ∀ l : ℕ, 1 ≤ l → ∀ n : ℝ, 1 ≤ n → n ≤ A * Waits.freq R a l →
      φ n ≤ Real.sqrt (I (Waits.freq R a l)) * H (l-1)) :
    AllWeights φ (sineCoefficient (u 0)) (sineCoefficient (velocity u 0)) ∧
    PhysicalSingularity g φ T c u ∧ Counterexample g φ := by
  have hA : 0 < A :=
    pos_of_mul_pos_left ((Nat.cast_pos.mpr (h.data.positive (0,.F))).trans_le
      (h.data.location (0,.F)).2) (Waits.freq_pos hs.rpos hs.apos _).le
  have hw := h.data.weights hs.rpos hs.growth hA hμ hI
    (fun j => (hs.log_sq j).trans (hs.upper j)) hφ
  obtain ⟨X,Y,_,hsol,hreg,hbl⟩ := h.modal
  exact ⟨hw,with_data h.physical hw,_,_,T,X,Y,hw,hsol,hreg,hbl⟩

theorem conserved (h : FamilySolution ω R a L A μ C H (fun _ => 0) T c u)
    {t : ℝ} (ht : t ∈ Ico 0 T) : doubledEnergy u t = doubledEnergy u 0 := by
  simpa [spatialPower,dampedVelocity,sineSeries] using (h.physical.loss t ht).2.2.2.2.2

theorem weighted_undamped (h : FamilySolution ω R a L A μ C H (fun _ => 0) T c u)
    (hs : Schedule a R V S H) (hμ : 0 < μ)
    (hI : Tendsto I atTop (𝓝 0))
    (hφ : ∀ l : ℕ, 1 ≤ l → ∀ n : ℝ, 1 ≤ n → n ≤ A * Waits.freq R a l →
      φ n ≤ Real.sqrt (I (Waits.freq R a l)) * H (l-1)) :
    Weights.AllData φ (u 0) (velocity u 0) ∧ Weights.Breakdown φ := by
  have hp := (h.weighted hs hμ hI hφ).2.1
  exact ⟨hp.data,hp.undamped⟩

end Damping.Terminal.FamilySolution
