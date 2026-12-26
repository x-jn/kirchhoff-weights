module

public import Kirchhoff.Slow.TripleGrid
public import Kirchhoff.Dynamics.EndpointGerms
public import Kirchhoff.Cascade.CutFrame

@[expose] public section

/-!
# Switch cuts at prescribed full physical periods

At each end the phase is prescribed on the two supported modes. The
signed chart lifts exactly this mark, and the local return branch is
selected through its prescribed full period. The identification of
retained coordinates uses the same permutation as the finite chain.
-/

noncomputable section

open Filter Topology BoundedContinuousFunction

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Cascade Certificate.Symbolic
open Modal Modal.Mark
open RawOrbit (Space)

set_option maxRecDepth 4096

def tripleFrame (j : Letter) :
    Coords (signedSupport j true 0) ≃L[ℝ] Coords (signedSupport j false 0) :=
  match j with
  | .F => CutFrame.switchFrame .low
  | .G => CutFrame.switchFrame .high

theorem tripleFrame_low : tripleFrame .F = CutFrame.frame 0 := rfl
theorem tripleFrame_high : tripleFrame .G = CutFrame.frame 2 := rfl

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {j : Letter}
  {r : Estimate.Route} {right : Bool} {e : Fin 2 → ℝ}
  {t T : ℝ} {μ : State (Fin 2)}

/-- An arbitrary shifted positive crossing of the signed orbit gives the
full return at the same mark, without choosing a new phase. -/
theorem MarkedLanding.periodic_branch (h : D.MarkedLanding j r right e t μ)
    (hμ : μ ∈ sectionSet Flight.β Flight.level 0)
    (he : ∀ i, e i ^ 2 = 1) (hT : 0 < T)
    (hp : Function.Periodic
      (flow Flight.β (signedBase j (ordering j) ε).2
        (TripleFlight.initial (ordering j) (ArcWord.side j) ε (D.value j r 0))) T) :
    ∃ θ : Space → ℝ, ∃ b : Branch (signedSupport j right 0) (signedSupport j right 0),
      let z := (signedBase j (ordering j) ε,
        land (signedBase j (ordering j) ε) (signed w ε j r e 0) θ (signedSupport j right 0)
          (D.value j r 0))
      TailCuts.Endpoint (signedBase j (ordering j) ε) (signed w ε j r e 0) θ
        (D.value j r 0) b ∧ b.time z = T ∧ start z = liftState (signedSupport j right) μ := by
  obtain ⟨θ,_,hl,hi,hq⟩ := h
  let z := (signedBase j (ordering j) ε,
    land (signedBase j (ordering j) ε) (signed w ε j r e 0) θ (signedSupport j right 0)
      (D.value j r 0))
  have hp' : Function.Periodic (flow Flight.β (signedBase j (ordering j) ε).2
      (signed w ε j r e 0 (D.value j r 0))) T := by
    intro a
    rw [signed_zero,flow_reflect (liftSign_sq j he),flow_reflect (liftSign_sq j he),hp]
  have ha : arc z T = start z := by
    have hh := hl.arc_eq.self_of_nhds T
    rw [hp' _] at hh
    exact hh.trans (lift_read hl.meets.self_of_nhds).symm
  have hm : start z ∈ sectionSet Flight.β Flight.level (signedSupport j right 0) :=
    lift_mem_section hl.adm
  have hb : arc z T ∈ sectionSet Flight.β Flight.level (signedSupport j right 0) := by
    rw [ha]
    exact hm
  obtain ⟨b,hs,ht,_⟩ := exists_branch hl.adm
    (signedBase_pos j (ordering j) ε (signedSupport j right 0)) hb.1 hb.2.1 univ_mem
  refine ⟨θ,b,⟨hl,hi,hs,ht.symm ▸ hT,?_⟩,ht,?_⟩
  · change read _ (arc z (b.time z)) = z.2
    rw [show b.time z = T from ht,ha]
    exact read_lift _ _ _ _
  · have hg : liftState (signedSupport j right) μ ∈
        sectionSet Flight.β Flight.level (signedSupport j right 0) := by
      simpa only [sectionSet, Set.mem_ofPred_eq, liftState_fst, liftState_snd,
        energy_liftState] using hμ
    rw [hq]
    exact lift_read hg

variable (D j)

/-- A connection between two prescribed planar marks, in the full
three-mode section. The middle flight is chosen on the actual matched
orbit. Both tail branches use the prescribed periods. -/
theorem grid_at_marks (e : Fin 2 → ℝ) (he : ∀ i, e i ^ 2 = 1) (tL tR : ℝ)
    {μ ν : State (Fin 2)}
    (hμ : μ = reflectPairs e (Certificate.FlightTails.path
      (before (dilation ε) j) (D.point j .issuer 0) tL))
    (hm : μ ∈ sectionSet Flight.β Flight.level 0)
    (hν : ν = reflectPairs (nextSign w ε j e) (Certificate.FlightTails.path
      (after (dilation ε) j) (D.point j .receiver 0) tR))
    (hn : ν ∈ sectionSet Flight.β Flight.level 0) :
    ∃ b : Cut (signedSupport j false 0) (signedSupport j true 0),
      ∃ x : ℤ →ᵇ Coords (signedSupport j false 0), ∃ l u,
      b.Nominal (signedBase j (ordering j) ε) x l u ∧
      start (signedBase j (ordering j) ε,l) = liftState (signedSupport j false) μ ∧
      start (b.target (signedBase j (ordering j) ε,u)) = liftState (signedSupport j true) ν ∧
      b.time 0 (signedBase j (ordering j) ε,l) =
        fullTime (before (dilation ε) j) (D.point j .issuer) (pastHits j) ∧
      b.time 2 (signedBase j (ordering j) ε,u) =
        fullTime (after (dilation ε) j) (D.point j .receiver) (futureHits w ε j) ∧
      b.frame = tripleFrame j := by
  obtain ⟨hl,hpl⟩ := D.issuer_flow_period j (ordering j)
  obtain ⟨hr,hpr⟩ := D.receiver_flow_period j (ordering j)
  have he' := nextSign_sq (w := w) (ε := ε) (j := j) he
  obtain ⟨φ,bL,hL,htl,hs⟩ := (D.exists_landing_issuer j he tL hμ hm).periodic_branch hm he hl hpl
  obtain ⟨ψ,bR,hR,htr,ht⟩ := (D.exists_landing_receiver j he' tR hν hn).periodic_branch hn he' hr hpr
  obtain ⟨fly,x,hx⟩ := D.grid_nominal j e he hL hR htl htr (tripleFrame j)
  refine ⟨⟨bL,fly,bR,tripleFrame j⟩,x,_,_,hx,hs,?_,htl,?_,rfl⟩
  · simpa only [Cut.target, ContinuousLinearEquiv.symm_apply_apply] using! ht
  · simpa only [Cut.time, Function.comp_apply, Cut.target,
      ContinuousLinearEquiv.symm_apply_apply] using! htr

end Kirchhoff.Slow.Chain.Pattern.Paired
