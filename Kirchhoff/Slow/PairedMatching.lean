module

public import Kirchhoff.Slow.PlanarMarks
public import Kirchhoff.Slow.RawLanding

@[expose] public section

/-!
# Simultaneous block matching for the two replacements

Both sets of limiting turns and the two cutoff radii are chosen before the
detuning. The six bounded trajectories are obtained on that common scale.
Their periodic endpoints lie on the prescribed invariant planes and give
actual periodic shadows in the certified rectangles. The same solutions
serve as endpoints of the planar links, including the rescaled last link.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern

open Filter Topology
open Cascade Itinerary Estimate Certificate Certificate.Symbolic

set_option maxRecDepth 4096

/-- The witnesses are for a fixed detuning on the common energy surface. -/
structure Paired (w : AllRows) (ε : ℝ) where
  choices : Prepared w ε
  cutoff : ∀ j, WordSolvers.Cutoff w j
  m : ℝ
  positive : 0 < m
  C : Letter → ℝ
  J : Letter → ℝ
  fits : WordSolvers.Fits w m ε
  ready : ∀ j, (cutoff j).Ready (offset j) ε m (C j) (J j)
  regular : ∀ j r i, ∀ᶠ z in 𝓝 ((ready j).toPrepared.physical r i),
    Flight.Landing (ArcWord.side j) (offset j) ((WordSolvers.input w j).path ε r i) (ε,z)


/-- One common threshold for the two fast and four slow endpoint
applications and the two full connections. -/
theorem paired (w : AllRows) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Nonempty (Paired w ε) := by
  obtain ⟨b,_,m,hm,C,J,hP⟩ := WordSolvers.eventually_matched w offset 1
  have hG := eventually_all.mpr fun j =>
    WordSolvers.flight_landing_near_eventually w j (b j).c m
  filter_upwards [prepare w, hP,
    (WordSolvers.eventually_fits w m).filter_mono nhdsWithin_le_nhds, hG]
    with ε hε hR hf hg
  exact ⟨⟨hε,b,m,hm,C,J,hf,hR,fun j => hg j (hR j).toPrepared⟩⟩

namespace Paired

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (j : Letter)

/-- The three fixed points share one physical return law and the same
cutoffs. -/
abbrev solution := (D.ready j).toPrepared

abbrev value (r : Route) := (D.solution j).physical r

abbrev nodes (w : AllRows) (ε : ℝ) (j : Letter) (r : Route) :=
  (WordSolvers.input w j).path ε r

abbrev point (r : Route) := WordSolvers.point (D.solution j) r

theorem good (r : Route) (i : ℤ) :
    Flight.Good (ArcWord.side j) (offset j) (ε,D.value j r i) :=
  (D.regular j r i).self_of_nhds.toGood

theorem advances (r : Route) (i : ℤ) :
    D.value j r (i+1) = WordSolvers.physicalMap j ε (nodes w ε j r i) (D.value j r i) :=
  WordSolvers.physical_advances (D.solution j) r i


theorem inverse (r : Route) : ∃ K, Bilateral.HasInverse
    (fun i => fderiv ℝ (WordSolvers.physicalMap j ε (nodes w ε j r i)) (D.value j r i))
    (fun _ => 1) K :=
  WordSolvers.physical_inverse (D.solution j) r

theorem sampled (r : Route) (s : Matching.Partition) {N : ℕ}
    (hN : ∀ k, s.length k ≤ N) :
    ∃ K, Bilateral.HasInverse
      (fun k => fderiv ℝ (s.flights (WordSolvers.physicalMap j ε ∘ nodes w ε j r) k)
        (D.value j r (s.start k))) (fun _ => 1) K :=
  WordSolvers.physical_sampled (D.solution j) r s hN


theorem issuer_orbit :
    SectionOrbit (Nearby.returnMap (before (dilation ε) j)) (left j) (D.point j .issuer) :=
  WordSolvers.issuer_left (D.solution j) D.fits

theorem receiver_orbit :
    SectionOrbit (Nearby.returnMap (after (dilation ε) j))
      (right j (highCount w ε j) (lowCount w ε j)) (D.point j .receiver) :=
  WordSolvers.receiver_right (D.solution j) D.fits

def endpoints (i : Fin 4) : ℤ → Plane :=
  if i = 0 then D.point .F .issuer else
  if i = 1 then D.point .F .receiver else
  if i = 2 then D.point .G .issuer else D.point .G .receiver

theorem vertices : Vertices w ε D.endpoints := by
  intro i
  fin_cases i
  · exact D.issuer_orbit .F
  · exact D.receiver_orbit .F
  · exact D.issuer_orbit .G
  · exact D.receiver_orbit .G


/-- The actual matched section values are the same vertices as those used
by the two joining orbits. In particular the final target is the original
issuer with the common increase of its two frequencies. -/
theorem both_links :
    (∃! z, Joined w ε .F (after (dilation ε) .F)
      (D.point .F .receiver) z (D.point .G .issuer)) ∧
    (∃! z, Joined w ε .G (after (dilation ε) .G)
      (D.point .G .receiver) z (D.point .F .issuer)) :=
  D.vertices.planar_links D.choices

/-- The first hit of the receiver belongs to the periodic right-hand
part of the connecting itinerary. -/
def firstRight (w : AllRows) (ε : ℝ) (j : Letter) : ℤ :=
  let I := WordSolvers.input w j
  Schedule.hitStart I.W I.α I.L I.β I.H I.p ε 1

theorem issuer_labels {i : ℤ} (hi : i < 0) :
    nodes w ε j .connecting i = nodes w ε j .issuer i :=
  WordSolvers.labels_left j (WordSolvers.α w j) (WordSolvers.L w j)
    (WordSolvers.β w j) (WordSolvers.H w j) (WordSolvers.plan w j).p ε hi

theorem receiver_labels {i : ℤ} (hi : 0 ≤ i) :
    nodes w ε j .connecting (firstRight w ε j + i) = nodes w ε j .receiver i :=
  Schedule.labels_right _ _ _ _ _ _ _ hi


abbrev pastHits (j : Letter) : ℕ := (low j).hits

abbrev futureHits (w : AllRows) (ε : ℝ) (j : Letter) : ℕ :=
  cycle j (highCount w ε j) (lowCount w ε j)

theorem issuer_shadow :
    Shadow (Nearby.returnMap (before (dilation ε) j)) (left j)
      (D.point j .issuer) (pastHits j) := by
  cases j
  · exact D.vertices.shadow D.choices 0
  · exact D.vertices.shadow D.choices 2

theorem receiver_shadow :
    Shadow (Nearby.returnMap (after (dilation ε) j))
      (right j (highCount w ε j) (lowCount w ε j)) (D.point j .receiver) (futureHits w ε j) := by
  cases j
  · exact D.vertices.shadow D.choices 1
  · exact D.vertices.shadow D.choices 3

theorem first_code :
    nodes w ε j .issuer = left j := rfl

theorem last_code :
    nodes w ε j .receiver = right j (highCount w ε j) (lowCount w ε j) := by
  change labels (Schedule.periodic (WordSolvers.select j)
    (WordSolvers.α w j) (WordSolvers.L w j) (WordSolvers.β w j) (WordSolvers.H w j) ε) = _
  rw [WordSolvers.periodic_eq]
  rfl


theorem issuer_value (i : ℤ) :
    D.value j .issuer i = (D.point j .issuer i, PhysicalLift.axis false) :=
  WordSolvers.physical_issuer (D.solution j) D.fits i

theorem receiver_value (i : ℤ) :
    D.value j .receiver i = (D.point j .receiver i, PhysicalLift.axis true) :=
  WordSolvers.physical_receiver (D.solution j) D.fits i

theorem issuer_periodic : Function.Periodic (D.value j .issuer) (pastHits j : ℤ) := by
  intro i
  rw [D.issuer_value, D.issuer_value, (D.issuer_shadow j).periodic]

theorem receiver_periodic :
    Function.Periodic (D.value j .receiver) (futureHits w ε j : ℤ) := by
  intro i
  rw [D.receiver_value, D.receiver_value, (D.receiver_shadow j).periodic]

end Paired

end Kirchhoff.Slow.Chain.Pattern
