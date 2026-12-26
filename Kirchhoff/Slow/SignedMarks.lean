module

public import Kirchhoff.Slow.PlanarMarks
public import Kirchhoff.Dynamics.SignedProfiles

@[expose] public section

/-!
# Choosing a mark after the prescribed reflections

The positive crossing is selected on the signed physical trajectory. Its
return time is the same doubled word time used by the embedded endpoints.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern

open Filter Topology Certificate Certificate.Symbolic Modal.Mark

variable {w : AllRows} {ε : ℝ} {a : Fin 4 → ℤ → Plane}

theorem Vertices.entry (hx : Vertices w ε a) (hw : Prepared w ε) (i : Fin 4) :
    Nearby.entry (code w ε i) (freq ε i) = a i 0 :=
  congrFun (Planar.orbit_eq (path w ε i) (hw.ready i).tested (hx i)) 0

theorem Vertices.signed_marked (hx : Vertices w ε a) (hw : Prepared w ε)
    (e : Fin 4 → Fin 2 → ℝ) (he : ∀ r j, e r j ^ 2 = 1) (i : Fin 4) :
    ∃ q : Params (0 : Fin 2), ∃ b : Branch (0 : Fin 2) 0, ∃ t : ℝ,
      q.1 = Nearby.settings (freq ε i) ∧ q ∈ b.source ∧
      0 < b.time q ∧ b.map q = q.2 ∧
      (∀ u, fderiv ℝ (b.flight q.1) q.2 u = u → u = 0) ∧
      b.time q = fullTime (freq ε i) (a i) (hits w ε i) ∧
      t ∈ Set.Ico 0 (b.time q) ∧
      Modal.Mark.start q = Modal.reflectPairs (e i) (FlightTails.path (freq ε i) (a i 0) t) := by
  have hh := (hw.ready i).positive
  have ht := (hw.ready i).tested
  have hs := hx.shadow hw i
  obtain ⟨b,f,S,hb,hk⟩ := Nearby.exists_signed_profile (e i) (he i) hs.path hh
    ((hw.neighborhoods i).mono (fun _ h => h.tested)) hs.pos hs.code
  have hv := hk.self_of_nhds
  have hq := f.source hv.base
  let q : Params (0 : Fin 2) := (Nearby.settings (freq ε i), f.point (Nearby.settings (freq ε i)))
  refine ⟨q,b,S (freq ε i),rfl,hq,hb (b.time_mem _ hq),f.fixed hv.base,?_,?_,?_,?_⟩
  · intro u hu
    have hi := f.invertible _ hv.base _ (f.point_mem _ hv.base)
    apply hi.injective
    rw [map_zero,b.sectionDerivative_apply hq]
    exact sub_eq_zero.mpr hu
  · rw [show b.time q = _ from hv.period, Nearby.profilePeriod_eq hs.path ht hs.code,
      hx.entry hw i, hs.doubled_duration]
  · rw [show b.time q = _ from hv.period]
    exact ⟨hv.phase.1.le,hv.phase.2⟩
  · rw [show Modal.Mark.start q = _ from hv.start_eq, Nearby.atPhase, hx.entry hw i]
    rfl

end Kirchhoff.Slow.Chain.Pattern
