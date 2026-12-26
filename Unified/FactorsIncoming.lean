module

public import Unified.FactorsMatrices

@[expose] public section

/-!
# The incoming half in chronological order

The target branch acts on the target frame. The first return
after the flight begins at index one. Its physical transfer has
the same orientation as the corresponding route entry.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Modal Modal.Mark Directions Weights.Coupled BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}

def inCell (b : Cut r k) (x : Cut.Base ι → ℤ →ᵇ Coords r)
    (u : Cut.Base ι → Coords r) (h : ι → ℝ) (ρ : ℝ) : Cell where
  period q := nativeMatrix b 2 u ((q,h),ρ)
  arc n q := nativeMatrix b 2 (fun p => x p ((n:ℤ)+1)) ((q,h),ρ)
  flight q := nativeMatrix b 1 (fun p => x p 0) ((q,h),ρ)

open Cascade.Factors Cascade.MarkTemplates

variable {a f g β E lo hi : ℝ} {y : Key → MarkTemplates.Pair} {T : Key → ℝ}
    {P : CutAssembly.System a f g β E y T} {p K m : ℕ} [NeZero p] {z : Param p}

theorem in_nominal (H : Chosen (piecesOf P) a f g lo hi K z)
    (he : edgeData a f g (factors z) m ∈ CutAssembly.U P) (i : Label) :
    let e := edgeData a f g (factors z) m
    let q := Cut.params β E (active e)
    let ρ := localFreq a f g (factors z) m i
    let D := (itinerary P (factors z)).data i (2*m+1)
    ∀ (x : Cut.Base (Fin (modes e.1)) → ℤ →ᵇ CutAssembly.Chart e.1)
      (u : Cut.Base (Fin (modes e.1)) → CutAssembly.Chart e.1),
      x q = (P e.1).x (active e) →
      u q = (P e.1).b.markedRight a e.1 (CutAssembly.pair e.1) y (P e.1).v (active e) →
      let F := inCell (P e.1).b x u q.2 ρ
      F.period q.1 = D.U ∧ (∀ n, F.arc n q.1 = D.A n) ∧
      F.flight q.1 = D.flight := by
  intro e q ρ D x u hx hu F
  let B := (P e.1).b
  let R := itinerary P (factors z)
  have hU : D.U = R.U i (m+1) :=
    congrArg (R.U i) (show halfMark (2*m+1) = m+1 by unfold halfMark; omega)
  have hF : D.flight = R.flight i m :=
    congrArg (R.flight i) (show (2*m+1)/2 = m by omega)
  have hs := itinerary_steps P he i
  refine ⟨?_,fun n => ?_,?_⟩
  · change cutTransfer B 2 ((q,u q),ρ) = D.U
    rw [hu,hU]
    exact congrArg Prod.snd (itinerary_limits P H he i).2
  · change cutTransfer B 2 ((q,x q ((n:ℤ)+1)),ρ) = _
    rw [hx]
    have hn := hs.2.2 n
    unfold nativeStep at hn
    rw [Cut.tag_right (show 0 < (n:ℤ)+1 by omega)] at hn
    exact hn
  · change cutTransfer B 1 ((q,x q 0),ρ) = D.flight
    rw [hx,hF]
    exact hs.2.1

end Kirchhoff.Unified.Select
