module

public import Kirchhoff.Slow.PairedPassive
public import Kirchhoff.Slow.CutItinerary

@[expose] public section

/-!
# Passive inequalities at the cut endpoints

The rates are normalized by the generation of the endpoint, exactly as in
the lifted marked return. A planar edge has no missing oscillator. At a
replacement the remaining rate is the actual detuned or displaced rate
in the three-mode flight.
-/

noncomputable section

open Set Function

namespace Kirchhoff.Slow.Chain.Pattern

open Cascade Cascade.MarkTemplates Cascade.Factors Certificate Certificate.Symbolic Modal
open Modal.Mark

theorem rates_outside (ε : ℝ) (r : Fin 4) (d : Bool) (l : Fin (modes r))
    (hl : l ∉ range (inclusion d r)) :
    rates ε r l / dilation ε ^ MarkTemplates.offset d r = Paired.missing ε (phase d r) := by
  revert l
  fin_cases r <;> cases d <;> intro l <;> fin_cases l <;> intro hl <;>
    try first
      | exact False.elim (hl ⟨0, rfl⟩)
      | exact False.elim (hl ⟨1, rfl⟩)
  · change dilation ε * 1 * 1 / dilation ε ^ 0 = dilation ε
    simp
  · change 1 * 1 / dilation ε ^ 0 = 1
    simp
  · change dilation ε * (18 / 5) * 1 / dilation ε ^ 0 = dilation ε * (18 / 5)
    simp
  · change (18 / 5) * 1 / dilation ε ^ 0 = 18 / 5
    simp

namespace Marks

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (M : Marks w ε D.endpoints)
  {u : Fin 2 → ℝ}

/-- A further choice of signs on the physical phase has no effect on
the test at the missing oscillator. -/
theorem physical_trace (i : Fin 4) (hu : ∀ k, u k ^ 2 = 1) :
    2 < |Hill.trace (Hill.profile (1 / 2000) (freq ε i) (reflectPairs u (M.physical i)))
      (fullTime (freq ε i) (D.endpoints i) (hits w ε i)) (Paired.missing ε i)| := by
  have h := D.vertices.shadow D.choices i
  have ht := (D.choices.ready i).tested
  have hz : Nearby.entry (code w ε i) (freq ε i) = D.endpoints i 0 :=
    congrFun (h.unique _ (Planar.orbit_spec h.path ht)) 0
  have hs (k : Fin 2) : (u * M.e i) k ^ 2 = 1 := by rw [Pi.mul_apply, mul_pow, hu, M.unit, one_mul]
  have hh := D.profile_trace i hs (M.phaseTime i)
  rw [Nearby.profilePeriod_eq h.path ht h.code, Nearby.atPhase, hz, h.doubled_duration,
    reflect_mul] at hh
  exact hh

theorem outside_trace (r : Fin 4) (d : Bool) (hu : ∀ k, u k ^ 2 = 1)
    (l : Fin (modes r)) (hl : l ∉ range (inclusion d r)) :
    let i := phase d r
    2 < |Hill.trace (Hill.profile (1 / 2000) (freq ε i) (reflectPairs u (M.physical i)))
      (fullTime (freq ε i) (D.endpoints i) (hits w ε i))
      (rates ε r l / dilation ε ^ MarkTemplates.offset d r)| := by
  rw [rates_outside ε r d l hl]
  exact M.physical_trace D _ hu

theorem vertex_trace (r : Fin 4) (d : Bool) (hu : ∀ k, u k ^ 2 = 1)
    (l : Fin (modes r)) (hl : l ∉ range (inclusion d r)) :
    let k := vertexKey ε (phase d r)
    2 < |Hill.trace (Hill.profile (1 / 2000) k.2 (reflectPairs u (M.y k)))
      (M.T k) (rates ε r l / dilation ε ^ MarkTemplates.offset d r)| := by
  have hh := M.outside_trace D r d hu l hl
  dsimp only at hh ⊢
  rw [← M.physical_eq, (M.nominal _).1, show (vertexKey ε (phase d r)).2 = _ from
    freq_key ε (phase d r)]
  exact hh

end Marks

end Kirchhoff.Slow.Chain.Pattern
