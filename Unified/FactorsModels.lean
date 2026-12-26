module

public import Unified.FactorsVisit
public import Unified.SelectPhysical
public import Unified.SelectIncoming
public import Weights.OldCutBox

@[expose] public section

/-!
# The physical selector and the old-mode periods

The ideal array labels the edge. The whole displaced frequency vector
supplies the actual coefficient and the spectator frequency on it.
The identities apply independently at each forecast reading.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights Weights.CutReference Weights.Coupled Metric Set Modal.Mark
open Forecast (Parameter)

variable {a f g β E δ D R : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B V y T} {X : Four m P} {p K M n s t : ℕ} [NeZero p]
    {w : Label → ℝ} {q : Parameter} {i : Label}

theorem physical_input (ha : 0 < a) (hf : 0 < f) (hfg : f < g) (hR : 0 < R)
    (hz : actualQuad a f g w R M ∈ closedBall (1 : Profile.Quad) δ)
    (hq : q ∈ closedBall (β,E) δ) :
    (q,physicalRates w R a M) ∈ Old.inputs a f g β E (Fin.ofNat 4 M) δ :=
  ⟨(q,actualQuad a f g w R M),⟨hq,hz⟩,Prod.ext rfl (rates_eq ha hf hfg hR w M).symm⟩

theorem cell_periods (H : Room X δ D)
    (ha : 0 < a) (hf : 0 < f) (hfg : f < g) (hR : 0 < R)
    (hz : actualQuad a f g w R M ∈ closedBall (1 : Profile.Quad) δ)
    (hq : q ∈ closedBall (β,E) δ) (b : Values p) (i : Label) :
    let j := Fin.ofNat 4 M
    let u := (q,physicalRates w R a M)
    let ρ := scaled w R a (M/4) i
    let F := physical (models X) a f g b w R M i
    let G := physical (targetModels X) a f g b w R M i
    let W := fun k => ofPairOp ((Old.visitPeriod X j u k).U ρ)
    F.period q = ofPairOp ((nativePeriod m P j false u).U ρ) ∧
    G.period q = ofPairOp ((nativePeriod m P j true u).U ρ) ∧
    (∀ k, F.arc k q = W (-((k+1 : ℕ):ℤ))) ∧
    F.flight q = W 0 ∧ G.flight q = W 0 ∧
    ∀ k, G.arc k q = W ((k:ℤ)+1) := by
  intro j u ρ F G W
  have hp := Old.inputs_inside H j (physical_input ha hf hfg hR hz hq)
  have hc := (X j).continued u hp
  have hi := (X j).identified u hp
  have h := cells_of_marks (P := P) hi hc.first hc.last (X j).x ρ
  exact ⟨h.1,h.2,cells_of_orbit hc.toOrbit
    (m.left (P j) (nominalRates a f g j)) (m.right (P j) (nominalRates a f g j)) ρ⟩

theorem transfers_period (H : Room X δ D)
    (ha : 0 < a) (hf : 0 < f) (hfg : f < g) (hR : 0 < R)
    (hz : actualQuad a f g w R M ∈ closedBall (1 : Profile.Quad) δ)
    {v : ℕ → ℕ → Parameter} (hq : v n t ∈ closedBall (β,E) δ)
    (b : Values p) (U : Label → ℕ → Op) (s : ℕ) (i : Label) :
    let j := Fin.ofNat 4 M
    let u := (v n t,physicalRates w R a M)
    let ρ := scaled w R a (M/4) i
    transfers X b w R M s U v n i (s+t) =
      ofPairOp ((Old.visitPeriod X j u ((t:ℤ)-n)).U ρ) := by
  intro j u ρ
  have hp := Old.inputs_inside H j (physical_input ha hf hfg hR hz hq)
  rw [transfers_after]
  simp only [fill,suffix,Nat.add_sub_cancel_left]
  exact cutTransfer_period (((X j).continued u hp).mem _) ρ

end Kirchhoff.Unified.Select
