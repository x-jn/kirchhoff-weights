module

public import Kirchhoff.Slow.FastFrame
public import Kirchhoff.Slow.CodedMatching

@[expose] public section

/-!
# Absolute and translated coordinates in the coded matching model

Both cutoffs are applied to absolute section coordinates. Consequently the
same finite table represents hits of the transition and of either limiting
background, wherever their directed edges agree.
-/

noncomputable section

namespace Kirchhoff.Slow.FastFlight

open Certificate.Symbolic Increments Estimate Itinerary

/-- Pulling both rows back along the coded orbit gives precisely the
translated formula used for two-sided matching. -/
theorem model_centered {I : Route.Input}
    (hG : I.G = edge Certificate.Physical.returnMap)
    (c f : ContDiffBump (0 : ℝ)) (V : Route.FastTable) (T : HitTable)
    {ε : ℝ} (he : I.Fits ε) (r : Route) :
    Matching.System.Centered (I.model c f V T he r) ε (I.base ε r)
      (edges (I.path ε r)) (full c V ε (fun i => pairStep c f T i (ε, 0))) := by
  apply centered_of
  · intro i
    have h := (I.orbit (I.σ ε r)).2 i
    rw [hG] at h
    exact h
  · intro i
    change fderiv ℝ (OnPath I.G (I.path ε r) i) (I.base ε r i) = _
    rw [hG]
    rfl
  · intro i
    change FastRemainder.Q c _ (OnPath I.G (I.path ε r) i) ε (I.base ε r i) = _
    rw [hG]
    rfl
  · intro i w
    change pairStep c f T (I.path ε r i) (ε, 0) (w.1 + I.base ε r i, w.2) = _
    rw [add_comm w.1]


/-- Local joint smoothness on the full matching box, used for convergence
of the linearized returns on the two tails. -/
theorem model_smooth {I : Route.Input}
    (hG : I.G = edge Certificate.Physical.returnMap)
    {c f : ContDiffBump (0 : ℝ)} {V : Route.FastTable} {T : HitTable}
    {ε R ρ L : ℝ} (he : I.Fits ε) (r : Route) (i : ℤ) (z η : Pair)
    (hV : ∀ ij, FastRemainder.Uniform c (V ij) (H ij) R ρ L)
    (hT : ContDiff ℝ 2 (centeredStep c f T (I.σ ε r) (I.base ε r) ε i))
    (hε : |ε| ≤ ρ) (hz : ‖I.base ε r i‖ + ‖z‖ < R) :
    ContDiffAt ℝ 2 ((I.model c f V T he r).hit ε i) (z, η) := by
  let S := I.model c f V T he r
  have hQ : ContDiffAt ℝ 2 (fun p : Pair × Pair => S.Q i p.1 p.2) (z, η) := by
    change ContDiffAt ℝ 2 (fun p : Pair × Pair =>
      FastRemainder.Q c (V (edges (I.path ε r) i)) (OnPath I.G (I.path ε r) i)
        ε (I.base ε r i) p.1 p.2) (z, η)
    rw [hG]
    exact ((hV (edges (I.path ε r) i)).fast_smooth hε hz η).of_le (by norm_num)
  have hA : ContDiff ℝ 2 (fun p : Pair × Pair => S.A i p.1) :=
    (S.A i).contDiff.comp contDiff_fst
  exact (hA.contDiffAt.add hQ).prodMk
    (contDiffAt_snd.add ((contDiffAt_const (c := ε)).smul hT.contDiffAt))

end Kirchhoff.Slow.FastFlight
