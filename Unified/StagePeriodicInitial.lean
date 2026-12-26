module

public import Unified.StagePeriodicNative

@[expose] public section

/-! # The physical coordinates of a moving mark -/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade Stage.Restore Stage.Loss
open Damping.Arcs
open Damping.Transfer.Modal (relative)

def initial (n : ℕ) (z : Pair) (i : Label) : ℝ × ℝ :=
  if i ∈ supportAt n then (z.1 (index i),z.2 (index i)) else 0

theorem initial_eq (n : ℕ) (z : Pair) (p : Data) (χ D : ℝ) (i : Label) :
    (pad (supportAt n) (readX p z χ) i 0,
      pad (supportAt n) ((orbit n p z D).readAt χ).v i 0) = initial n z i := by
  by_cases hi : i ∈ supportAt n <;>
    simp [pad,initial,hi,readX,x,Orbit.readAt,orbit]

theorem returned (n : ℕ) {z : Pair} {p : Data} {D χ : ℝ}
    (hχ : 0 < χ) (hp : Modal.flow p.1.1 p.2 z D = z) :
    (pad (supportAt n) (readX p z χ) (low n) (D/χ),
      pad (supportAt n) ((orbit n p z D).readAt χ).v (low n) (D/χ)) =
        (z.1 0,z.2 0) := by
  simp only [pad,ite_eq_left (low_support n),readX,x,Orbit.readAt,orbit,
    mul_div_cancel₀ D hχ.ne',hp]
  rfl

end Kirchhoff.Unified.Forecast.Native
