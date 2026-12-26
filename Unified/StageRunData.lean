module

public import Unified.StagePeriodic
public import Unified.StageLossRates

@[expose] public section

/-!
# Reading the new dynamics in the source units

The measured modal trace is bounded both on the uniform comparison
window and on the shorter physical stop. The input frequency box also
supplies all label tests used by the kinetic budget.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Waits Damping.Arcs Finset
open Damping.Sparse (runTrace)
open Damping.Transfer.Modal (relative decay)

variable {σ : Type} {p M K s : ℕ} {c : Clock σ p (M+1)}
    {a R β A L H T ε : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {V : ℕ → ℝ} {y : Run}

theorem expanded_parameters (hf : Forecast.EdgeBox a R β A L H V c.short c.long ω γ M) :
    Loss.Parameters β V ω γ M := by
  have hi {i : Label} (h : introEdge i ≤ M) := mem_support.mpr (Nat.lt_succ_of_le h)
  refine ⟨hf.upper,fun i h => hf.pos i (hi h),fun i h => hf.sign i (hi h),
    fun i h => hf.drag i (hi h) _ (hf.hi i (hi h))⟩

variable (v : (runTrace c β ω γ y).Valid a R A L H T ε V c.short c.long c.out c.N)
    (hs : s ∈ Ico (c.center M) c.N)
include v hs

theorem new_window {D : ℝ} (hD : D ∈ Set.Icc 0 T) :
    Bounded (support (M+1)) β H D (err V R a (M/4)) (arcWeight a R M)
      (relative a R (M/4) ω) (decay a R β (M/4) ω γ) (y.x s) (y.v s) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hs
  have hp := v.bounded hu hD
  simp only [runTrace,radius,c.owner_eq hl hu,nodeGen_of_edge _ _ _ hl hu] at hp
  exact hp

theorem new_edge_box : Forecast.EdgeBox a R β A L H V c.short c.long ω γ M := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hs
  have hp := v.box s hu
  simp only [runTrace,c.owner_eq hl hu,nodeGen_of_edge _ _ _ hl hu] at hp
  exact hp

end Kirchhoff.Unified.Stage.Restore.Clock
