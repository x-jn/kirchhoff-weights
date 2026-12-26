module

public import Weights.FactorsCut
public import Weights.FactorsChain

@[expose] public section

/-!
# The two limiting steps of a native cut

Both endpoints are the actual fixed marks of the given continuation.
The frame at the target, the inserted zero coordinate and the signs
of the section do not change their respective passive generators.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Modal Modal.Mark Factors MarkTemplates PassiveTransfer

variable {a f g β E : ℝ} {y : Key → MarkTemplates.Pair} {T : Key → ℝ}
    (P : CutAssembly.System a f g β E y T) {e : EdgeData}

def firstStep (e : EdgeData) (ρ : ℝ) : ℝ × Directions.Op :=
  cutStep (P e.1).b 0 ((Cut.params β E (active e),
    Cut.markedLeft a e.1 (CutAssembly.pair e.1) y (P e.1).v (active e)),ρ)

def lastStep (e : EdgeData) (ρ : ℝ) : ℝ × Directions.Op :=
  cutStep (P e.1).b 2 ((Cut.params β E (active e),
    (P e.1).b.markedRight a e.1 (CutAssembly.pair e.1) y (P e.1).v (active e)),ρ)

private theorem active_edge_eq (he : e ∈ CutAssembly.U P) :
    Cut.edge e.1 (CutAssembly.pair e.1) (active e) = e := by
  have h := Cut.edge_active (pair := CutAssembly.pair e.1)
    (placement e.1) (placement_inclusion e.1) he.1
  rwa [placement_active] at h

theorem endpoint_profile (he : e ∈ CutAssembly.U P) (d : Bool) :
    Factors.profile β (active e)
        (Cut.markedState a e.1 (CutAssembly.pair e.1) y (P e.1).v d (active e)) =
      Factors.profile β (endpoint d e) (signedState a y (fun _ => 1) d e) := by
  rw [Cut.markedState, ModalTail.lifted_profile (CutAssembly.pair e.1 d)
    (Cut.endpoint_edge e.1 (CutAssembly.pair e.1) (active e) d),
    active_edge_eq P he]
  have ho : ∀ _ : Fin 2, (1:ℝ)^2 = 1 := by simp
  funext s
  simp only [Factors.profile,signedState,flow_reflect ((P e.1).signs d),
    coeff_reflect ((P e.1).signs d),flow_reflect (e := fun _ : Fin 2 => 1) ho,
    coeff_reflect (e := fun _ : Fin 2 => 1) ho]

theorem endpoint_steps (he : e ∈ CutAssembly.U P) (ρ : ℝ) :
    let X := piecesOf P () e
    firstStep P e ρ = (X.S,euclidean X.P ρ 0 X.S) ∧
    lastStep P e ρ = (X.T,euclidean X.Q ρ 0 X.T) := by
  intro X
  let B := (P e.1).b
  let q := Cut.params β E (active e)
  let l := Cut.markedLeft a e.1 (CutAssembly.pair e.1) y (P e.1).v (active e)
  let u := B.markedRight a e.1 (CutAssembly.pair e.1) y (P e.1).v (active e)
  obtain ⟨hl,hu,ht,hs⟩ := (P e.1).marks (active e) he.2
  have hL : B.time 0 (q,l) = X.S := ht.trans (congrArg (duration a T false) (active_edge_eq P he))
  have hU : B.time 2 (q,u) = X.T := hs.trans (congrArg (duration a T true) (active_edge_eq P he))
  have hp : Factors.profile β (active e) (start (q,l)) = X.P :=
    (congrArg (Factors.profile β (active e)) hl).trans (endpoint_profile P he false)
  have hq : Factors.profile β (active e) (start (B.target (q,u))) = X.Q :=
    (congrArg (Factors.profile β (active e)) hu).trans (endpoint_profile P he true)
  constructor
  · refine Prod.ext hL ?_
    change branchTransfer B.left ((q,l),ρ) = _
    rw [branchTransfer_eq]
    change euclidean (Factors.profile β (active e) (start (q,l))) ρ 0 (B.time 0 (q,l)) = _
    rw [hp,hL]
  · refine Prod.ext hU ?_
    change branchTransfer B.right (B.target (q,u),ρ) = _
    rw [branchTransfer_eq]
    change euclidean (Factors.profile β (active e) (start (B.target (q,u)))) ρ 0
      (B.time 2 (q,u)) = _
    rw [hq,hU]

theorem itinerary_limits {p K : ℕ} [NeZero p] {z : Param p} {lo hi : ℝ}
    (H : Chosen (piecesOf P) a f g lo hi K z) {m : ℕ}
    (he : edgeData a f g (factors z) m ∈ CutAssembly.U P) (i : Label) :
    let e := edgeData a f g (factors z) m
    let ρ := localFreq a f g (factors z) m i
    let R := itinerary P (factors z)
    firstStep P e ρ = (duration a T false e,R.U i m) ∧
    lastStep P e ρ = (duration a T true e,R.U i (m+1)) := by
  intro e ρ R
  have h := endpoint_steps P he ρ
  have ht := (path_joined P (zero_lt_one.trans H.grows) (factors z)).same_period
    (fun j => H.regular () j) f g (factors z) i m
  exact ⟨h.1,h.2.trans (Prod.ext rfl ht)⟩

end Kirchhoff.Weights.Coupled
