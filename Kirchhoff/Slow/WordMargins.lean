module

public import Kirchhoff.Slow.WordInput
public import Kirchhoff.Slow.PlanarLinks

@[expose] public section

/-!
# Returning a matched end orbit to the certified section

A common interior margin permits the same quadratic tube for all
periodic codes, including codes whose periods diverge as the detuning
goes to zero. Exact agreement of the lifted return with an end-plane
return then recovers the specified section orbit. The two resulting
shadows can be joined with the original phase convention.
-/

noncomputable section

namespace Kirchhoff.Slow.WordSolvers

open Filter
open scoped Topology
open Kirchhoff.Itinerary Kirchhoff.Cascade
open Kirchhoff.Certificate Kirchhoff.Certificate.Symbolic
open Chain Matching Estimate

set_option maxRecDepth 4096

variable (h : AllRows)

theorem frame_margin :
    ∃ A : ℝ, A < Section.radius ∧ ∀ σ i, ‖frameOrbit h σ i‖ ≤ A := by
  obtain ⟨η,hη,hb⟩ := (Planar.nominal h.raw_bounds).interior
  exact ⟨Section.radius - η, sub_lt_self _ hη, fun σ ↦ hb (path_labels σ) (h.orbit_spec σ)⟩

/-- A condition uniform in the complete word stream and the phase. -/
def Fits (M ε : ℝ) : Prop :=
  ∀ σ i (z : Plane), ‖z‖ ≤ M * ε ^ 2 → ‖frameOrbit h σ i + z‖ < Section.radius

theorem eventually_fits (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝 0, Fits h M ε := by
  obtain ⟨A,hA,hb⟩ := frame_margin h
  have hc : Continuous (fun ε : ℝ ↦ A + M * ε ^ 2) := by fun_prop
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (by simpa using hA : A + M * 0 ^ 2 < Section.radius))] with ε he
  intro σ i z hz
  exact (norm_add_le _ _).trans_lt ((add_le_add (hb σ i) hz).trans_lt he)

def corrected (σ : ℤ → Word) (z : Matching.Path Plane) (i : ℤ) : Plane :=
  chart (labels σ i) (frameOrbit h σ i + z i)

variable {h} {ε M : ℝ} {σ : ℤ → Word} {F : SectionMap}
  {S : Matching.System Plane Plane} {x : Matching.Pair Plane Plane}

theorem Fits.sectionOrbit (hf : Fits h M ε) (hb : Box ε M x) (hs : S.Solves ε x)
    (he : ∀ i, frameOrbit h σ (i + 1) +
        (S.A i (x.1 i) + S.Q i (x.1 i) (S.slowAt ε x i)) =
      OnPath (edge F) (labels σ) i (frameOrbit h σ i + x.1 i)) :
    SectionOrbit F (labels σ) (corrected h σ x.1) := by
  refine fromFrame (z := fun i ↦ frameOrbit h σ i + x.1 i) ⟨?_, ?_⟩
  · intro i
    exact (hf σ i _ ((x.1.norm_coe_le_norm i).trans hb.1)).le
  · intro i
    dsimp only
    rw [hs.1 i, he]


/-- On the inner part of the cutoff the fast equation is the unmodified
end-plane equation, with the derivative term cancelling exactly. -/
theorem Fits.sectionOrbit_of_lift {c : ContDiffBump (0 : ℝ)}
    {T : ℤ → FastRemainder.Datum → Plane}
    (hf : Fits h M ε) (hb : Box ε M x) (hs : S.Solves ε x)
    (ha : S.A = fast h σ)
    (hq : ∀ i, S.Q i = FastRemainder.Q c (T i)
      (OnPath (edge Physical.returnMap) (labels σ) i) ε (frameOrbit h σ i))
    (hη : ∀ i, ‖S.slowAt ε x i‖ ≤ c.rIn)
    (he : ∀ i, T i (ε, frameOrbit h σ i + x.1 i, S.slowAt ε x i) =
      OnPath (edge F) (labels σ) i (frameOrbit h σ i + x.1 i)) :
    SectionOrbit F (labels σ) (corrected h σ x.1) := by
  apply hf.sectionOrbit hb hs
  intro i
  rw [ha, hq, (frameOrbit_spec h σ).2 i, ← he]
  exact FastRemainder.Q_inner c (T i)
    (OnPath (edge Physical.returnMap) (labels σ) i) ε (frameOrbit h σ i) (x.1 i) (hη i)


/-- Use the two matched end orbits themselves in the intermediate
planar connection. The counts need only be positive. -/
theorem join_ends {j : Letter} {a b : ℤ → Plane}
    (ht : Planar.Tested F) (hd : Planar.ConservesArea F)
    (hr : 0 < count h j (high j) ε) (hs : 0 < count h j (low j) ε)
    (ha : SectionOrbit F (labels (Route.stream (select j)
      (α h j) (L h j) (β h j) (H h j) (plan h j).p ε .receiver)) a)
    (hb : SectionOrbit F (labels (Route.stream (select (other j))
      (α h (other j)) (L h (other j)) (β h (other j)) (H h (other j))
        (plan h (other j)).p ε .issuer)) b) :
    ∃! z, Chain.Link F j (count h j (high j) ε) (count h j (low j) ε) a z b := by
  rw [Route.stream, periodic_eq] at ha
  exact Chain.join_unique ht hd hr hs ha hb

end Kirchhoff.Slow.WordSolvers
