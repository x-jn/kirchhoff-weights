module

public import Unified.SelectPath
public import Weights.FactorsTransport
public import Weights.FactorsEndpoints
public import Weights.FactorsSampling

@[expose] public section

/-!
# Read a perturbed cut as a chronological outgoing cell

The operator of the first branch is the period at the source mark.
The outgoing arcs are indexed backwards from the middle flight but
their matrices act forward. At the original frequencies and physical
parameters these entries are those of the prepared itinerary.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Modal Modal.Mark Directions Weights.Coupled BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}

def outCell (b : Cut r k) (x : Cut.Base ι → ℤ →ᵇ Coords r)
    (l : Cut.Base ι → Coords r) (h : ι → ℝ) (ρ : ℝ) : Cell where
  period q := nativeMatrix b 0 l ((q,h),ρ)
  arc n q := nativeMatrix b 0 (fun p => x p (-((n+1 : ℕ):ℤ))) ((q,h),ρ)
  flight q := nativeMatrix b 1 (fun p => x p 0) ((q,h),ρ)

open Cascade.Factors Cascade.MarkTemplates

variable {a f g β E lo hi : ℝ} {y : Key → MarkTemplates.Pair} {T : Key → ℝ}
    {P : CutAssembly.System a f g β E y T} {p K m : ℕ} [NeZero p] {z : Param p}

theorem out_nominal (H : Chosen (piecesOf P) a f g lo hi K z)
    (he : edgeData a f g (factors z) m ∈ CutAssembly.U P) (i : Label) :
    let e := edgeData a f g (factors z) m
    let q := Cut.params β E (active e)
    let ρ := localFreq a f g (factors z) m i
    let D := (itinerary P (factors z)).data i (2*m)
    ∀ (x : Cut.Base (Fin (modes e.1)) → ℤ →ᵇ CutAssembly.Chart e.1)
      (l : Cut.Base (Fin (modes e.1)) → CutAssembly.Chart e.1),
      x q = (P e.1).x (active e) →
      l q = Cut.markedLeft a e.1 (CutAssembly.pair e.1) y (P e.1).v (active e) →
      let F := outCell (P e.1).b x l q.2 ρ
      F.period q.1 = D.U ∧ (∀ n, F.arc n q.1 = adjugate (D.A n)) ∧
      F.flight q.1 = D.flight := by
  intro e q ρ D x l hx hl F
  let B := (P e.1).b
  let R := itinerary P (factors z)
  have hU : D.U = R.U i m :=
    congrArg (R.U i) (show halfMark (2*m) = m by unfold halfMark; omega)
  have hF : D.flight = R.flight i m :=
    congrArg (R.flight i) (show 2*m/2 = m by omega)
  have hs := itinerary_steps P he i
  refine ⟨?_,fun n => ?_,?_⟩
  · change cutTransfer B 0 ((q,l q),ρ) = D.U
    rw [hl,hU]
    exact congrArg Prod.snd (itinerary_limits P H he i).1
  · change cutTransfer B 0 ((q,x q (-((n+1 : ℕ):ℤ))),ρ) = _
    rw [hx]
    have hn := hs.1 n
    unfold nativeStep at hn
    rw [Cut.tag_left (show -((n+1 : ℕ):ℤ) < 0 by omega)] at hn
    exact hn
  · change cutTransfer B 1 ((q,x q 0),ρ) = D.flight
    rw [hx,hF]
    exact hs.2.1

end Kirchhoff.Unified.Select
