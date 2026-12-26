module

public import Kirchhoff.Dynamics.MarkSampling
public import Kirchhoff.Dynamics.MarkSymplectic
public import Kirchhoff.Dynamics.SampledInverse
public import Kirchhoff.Dynamics.TripleRank
public import Kirchhoff.Slow.TriplePaired

@[expose] public section

/-!
# Signed physical flights along the matched itineraries

The local flow identities use the same nonlinear return maps as the
inhomogeneous inverse estimates. A fixed sign at the first hit can be
chosen separately for each route. It persists throughout the route and
does not affect transversality. The duration of a grouped flight is
the difference of the two readings of the physical clock.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Kirchhoff

namespace Modal.HitGerms

open Slow.Matching Slow.TripleFlight

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  {β : ℝ} {h : ι → ℝ} {F : ℤ → E → E} {y : ℤ → E}
  {X : ℤ → E → State ι} {τ : ℤ → E → ℝ}

theorem clock_time (a : HitGerms β h F y X τ) (s : Partition) (k : ℤ) :
    time s F τ k (y (s.start k)) =
      clock (fun i => τ i (y i)) (s.start (k+1)) - clock (fun i => τ i (y i)) (s.start k) := by
  rw [a.time_eq, ← s.at_end]
  generalize s.length k = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc, clock_succ]
    ring

end Modal.HitGerms

namespace SignedGerms

open Slow Itinerary
open PhysicalLift (Order)
open Section (Side)
open RawOrbit (Space)

variable {s : Side} {δ ε : ℝ} {e : Fin 3 → ℝ} {z : Space}

theorem hitGerms (σ : Order) (l : ℤ → Node) (x : ℤ → Space)
    (ha : ∀ n, x (n+1) = F s δ ε (l n) (x n))
    (hl : ∀ n, ∀ᶠ y in 𝓝 (x n), Flight.Landing s δ (l n) (ε,y)) :
    Modal.HitGerms Flight.β (freq σ s δ ε) (F s δ ε ∘ l) x
      (chart σ s ε l) (fun _ => τ s δ ε) :=
  ⟨ha, fun n => (return_smooth _ (hl n).self_of_nhds.toGood).continuousAt,
    fun n => duration_continuous (hl n).self_of_nhds.toGood, fun n => hit_germ σ l n (hl n)⟩

theorem signed_hitGerms (σ : Order) (l : ℤ → Node) (x : ℤ → Space)
    (ha : ∀ n, x (n+1) = F s δ ε (l n) (x n))
    (hl : ∀ n, ∀ᶠ y in 𝓝 (x n), Flight.Landing s δ (l n) (ε,y))
    (he : ∀ k, e k ^ 2 = 1) :
    Modal.HitGerms Flight.β (freq σ s δ ε) (F s δ ε ∘ l) x
      (signedChart σ s ε l e) (fun _ => τ s δ ε) :=
  { hitGerms σ l x ha hl with germ := fun n => signed_hit_germ σ l n he (hl n) }

theorem signed_sampling (σ : Order) (l : ℤ → Node) (n : ℤ)
    (he : ∀ k, e k ^ 2 = 1) (hε : ε ≠ 0) (hz : TripleRank.AtHit s δ ε z) :
    ContDiffAt ℝ ∞ (signedChart σ s ε l e n) z ∧
    (∀ᶠ y in 𝓝 z, Modal.energy Flight.β (signedChart σ s ε l e n y) = Flight.level) ∧
    ∀ v : Space, ∀ t : ℝ, fderiv ℝ (signedChart σ s ε l e n) z v =
      t • Modal.field Flight.β (freq σ s δ ε) (signedChart σ s ε l e n z) → v = 0 := by
  rw [signedChart_eq]
  have hs := signed_orientation_sq σ s l he n
  exact ⟨TripleRank.smooth σ _ hz, TripleRank.energy σ hs hz, TripleRank.rank σ hs hε hz⟩

end SignedGerms

namespace Slow.Chain.Pattern.Paired

open Cascade Certificate.Symbolic SignedGerms
open Estimate (Route)
open PhysicalLift (Order)
open ArcWord (side)
open RawOrbit (Space)

set_option maxRecDepth 4096

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (j : Letter) (r : Route)
  (σ : Order) {e : Fin 3 → ℝ}

/-- The inhomogeneous inverse and signed flight germs use exactly the
same raw physical recurrence, before any grouping into marked legs. -/
theorem hitGerms (he : ∀ k, e k ^ 2 = 1) :
    Modal.HitGerms Flight.β (SignedGerms.freq σ (side j) (offset j) ε)
      (WordSolvers.physicalMap j ε ∘ nodes w ε j r) (D.value j r)
      (signedChart σ (side j) ε (nodes w ε j r) e) (fun _ => τ (side j) (offset j) ε) :=
  signed_hitGerms σ (nodes w ε j r) (D.value j r) (D.advances j r) (D.regular j r) he

theorem hitRegular (n : ℤ) :
    TripleRank.AtHit (side j) (offset j) ε (D.value j r n) :=
  TripleRank.atHit_of_landing (D.regular j r n).self_of_nhds

theorem hitSampling (he : ∀ k, e k ^ 2 = 1) (n : ℤ) :
    let χ := signedChart σ (side j) ε (nodes w ε j r) e n
    ContDiffAt ℝ ∞ χ (D.value j r n) ∧
    (∀ᶠ y in 𝓝 (D.value j r n), Modal.energy Flight.β (χ y) = Flight.level) ∧
    ∀ v : Space, ∀ t : ℝ, fderiv ℝ χ (D.value j r n) v =
      t • Modal.field Flight.β (SignedGerms.freq σ (side j) (offset j) ε) (χ (D.value j r n)) →
        v = 0 :=
  signed_sampling σ (nodes w ε j r) n he D.choices.positive.ne' (D.hitRegular j r n)

open TripleFlight (initial times clock)

/-- The signed chart at the hit is the value of the genuine orbit at the
physical clock time, including any initial reflection. -/
theorem signedChart_flow (he : ∀ k, e k ^ 2 = 1) (n : ℤ) :
    Modal.flow Flight.β (SignedGerms.freq σ (side j) (offset j) ε)
      (Modal.reflectPairs e (initial σ (side j) ε (D.value j r 0)))
      (clock (times (side j) (offset j) ε (D.value j r)) n) =
      signedChart σ (side j) ε (nodes w ε j r) e n (D.value j r n) := by
  rw [Modal.flow_reflect he]
  exact congrArg (Modal.reflectPairs e) (((D.triple_orbit j r).signed σ).lift_hit n)

/-- The same physical clock is used before and after arbitrary grouping. -/
theorem sampled_clock (s : Matching.Partition) (k : ℤ) :
    Modal.HitGerms.time s (WordSolvers.physicalMap j ε ∘ nodes w ε j r)
        (fun _ => τ (side j) (offset j) ε) k (D.value j r (s.start k)) =
      clock (times (side j) (offset j) ε (D.value j r)) (s.start (k+1)) -
      clock (times (side j) (offset j) ε (D.value j r)) (s.start k) :=
  (SignedGerms.hitGerms (PhysicalLift.order (side j) false) (nodes w ε j r)
    (D.value j r) (D.advances j r) (D.regular j r)).clock_time s k

open Modal.Mark (Coords Landing land sectionSet)

/-- The physical parameters are common to the entire marked route. -/
abbrev signedBase (j : Letter) (σ : Order) (ε : ℝ) : Cascade.Cut.Base (Fin 3) :=
  ((Flight.β, Flight.level), SignedGerms.freq σ (side j) (offset j) ε)

theorem signedBase_pos (j : Letter) (σ : Order) (ε : ℝ) (k : Fin 3) :
    0 < (signedBase j σ ε).2 k := by
  change 0 < SignedGerms.freq σ (side j) (offset j) ε k
  unfold SignedGerms.freq PhysicalLift.frequencies
  generalize σ k = i
  cases j <;> fin_cases i <;>
    simp [side, offset, Flight.ν, Flight.μ, PlanarArc.index, PlanarArc.other,
      Certificate.Physical.frequencies] <;> positivity

theorem marked_dim (k : Fin 3) :
    Module.finrank ℝ Space = Module.finrank ℝ (Coords k) := by
  change Module.finrank ℝ ((ℝ × ℝ) × ℝ × ℝ) = _
  rw [Modal.Mark.finrank_coords]
  norm_num [Module.finrank_prod]

/-- A prescribed positive crossing determines a local phase shift and an
invertible change of coordinates. The shift is measured from hit n. -/
theorem exists_landing_at (he : ∀ k, e k ^ 2 = 1) (n : ℤ) (k : Fin 3) (t : ℝ)
    (h : Modal.flow Flight.β (SignedGerms.freq σ (side j) (offset j) ε)
      (signedChart σ (side j) ε (nodes w ε j r) e n (D.value j r n)) t ∈
        sectionSet Flight.β Flight.level k) :
    ∃ θ : Space → ℝ, θ (D.value j r n) = t ∧
      Landing (signedBase j σ ε) (signedChart σ (side j) ε (nodes w ε j r) e n) θ k (D.value j r n) ∧
      (fderiv ℝ (land (signedBase j σ ε) (signedChart σ (side j) ε (nodes w ε j r) e n) θ k)
        (D.value j r n)).IsInvertible := by
  obtain ⟨hs, ha, hr⟩ := D.hitSampling j r σ he n
  obtain ⟨θ, hθ, ht⟩ := Landing.exists_at (p := signedBase j σ ε) (t := t)
    hs ha (signedBase_pos j σ ε k) h.1 h.2.1
  exact ⟨θ, ht, hθ, hθ.invertible (marked_dim k) hr⟩

theorem exists_landing (he : ∀ k, e k ^ 2 = 1) (k : Fin 3) (t : ℝ)
    (h : Modal.flow Flight.β (SignedGerms.freq σ (side j) (offset j) ε)
      (signedChart σ (side j) ε (nodes w ε j r) e 0 (D.value j r 0)) t ∈
        sectionSet Flight.β Flight.level k) :
    ∃ θ : Space → ℝ, θ (D.value j r 0) = t ∧
      Landing (signedBase j σ ε) (signedChart σ (side j) ε (nodes w ε j r) e 0) θ k (D.value j r 0) ∧
      (fderiv ℝ (land (signedBase j σ ε) (signedChart σ (side j) ε (nodes w ε j r) e 0) θ k)
        (D.value j r 0)).IsInvertible :=
  D.exists_landing_at j r σ he 0 k t h

end Slow.Chain.Pattern.Paired

end Kirchhoff
