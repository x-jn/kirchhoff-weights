module

public import Weights.OldCutRange
public import Weights.OldCutDecay
public import Weights.CutCommon
public import Weights.FactorsNative

@[expose] public section

/-!
# All four native cuts on the common box

The constants are uniform in all four frequency factors, the physical
reading and the distance to the flight. The bounds at the fixed ends
apply to the supported two-mode marks with their actual signs and
the change of generation.
-/

noncomputable section
namespace Kirchhoff.Weights.Old

open Cascade Cascade.Factors Cascade.MarkTemplates Modal Modal.Mark Filter Set Metric
open CutReference Coupled

variable {a f g β E δ D : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : CutAssembly.System a f g β E y T} {X : Four m P}

def inputs (a f g β E : ℝ) (r : Fin 4) (δ : ℝ) :=
  input a f g r '' (closedBall (β,E) δ ×ˢ closedBall (1 : Profile.Quad) δ)

theorem compact_inputs (a f g β E : ℝ) (r : Fin 4) (δ : ℝ) :
    IsCompact (inputs a f g β E r δ) :=
  ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
    (input_smooth a f g r).continuous

theorem inputs_inside (h : Room X δ D) (r : Fin 4) :
    inputs a f g β E r δ ⊆ closedBall ((β,E),nominalRates a f g r) (X r).d := by
  rintro _ ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩
  exact closedBall_subset_closedBall (half_le_self (X r).radius.le) (h.inside r q hq z hz)

theorem inputs_positive (h : Room X δ D) (r : Fin 4) :
    ∀ p ∈ inputs a f g β E r δ, 0 < p.1.1 := by
  rintro _ ⟨⟨q,z⟩,⟨hq,_⟩,rfl⟩
  have hd := (max_le_iff.mp (show max (dist q.1 β) (dist q.2 E) ≤ δ from mem_closedBall.mp hq)).1
  rw [Real.dist_eq] at hd
  change 0 < q.1
  linarith only [h.beta,(abs_le.mp hd).1]

/-- A chronological visit, before transport by the signs of the trial. -/
def visitPeriod (X : Four m P) (r : Fin 4) (p : MovingMarks.Base r) (n : ℤ) :=
  cutPeriod (P r).b (Cut.tag n) (p,(X r).x p n)

structure EdgeBox (X : Four m P) (r : Fin 4) (δ C : ℝ) : Prop where
  regular : ∀ d, UniformPeriod (nativePeriod m P r d) (inputs a f g β E r δ) C
  left : ∀ p ∈ inputs a f g β E r δ, ∀ n : ℕ, 0 < n →
    Period.Close (visitPeriod X r p (-(n:ℤ))) (nativePeriod m P r false p)
      (C * Real.exp (-δ)^n)
  right : ∀ p ∈ inputs a f g β E r δ, ∀ n : ℕ,
    Period.Close (visitPeriod X r p ((n:ℤ)+1)) (nativePeriod m P r true p)
      (C * Real.exp (-δ)^n)

theorem UniformPeriod.congr {Z : Type*} [PseudoMetricSpace Z]
    {f g : Z → Period} {S : Set Z} {C : ℝ}
    (h : UniformPeriod f S C) (he : EqOn f g S) : UniformPeriod g S C := by
  constructor
  · intro x hx
    rw [← he hx]
    exact h.valid _ hx
  · intro x hx y hy
    rw [← he hx,← he hy]
    exact h.smooth _ hx _ hy

theorem edge_box (h : Room X δ D) (r : Fin 4) :
    ∀ᶠ C : ℝ in atTop, EdgeBox X r δ C := by
  let s := inputs a f g β E r δ
  have hS := compact_inputs a f g β E r δ
  have hβ := inputs_positive h r
  have hs (p) (hp : p ∈ s) := (X r).smooth p (inputs_inside h r hp)
  have hc (p) (hp : p ∈ s) := (X r).continued p (inputs_inside h r hp)
  have hi (p) (hp : p ∈ s) := nativePeriod_fixed (P := P) ((X r).identified p (inputs_inside h r hp))
  have hx := uniform_approach hS (fun p hp => (hs p hp).1.continuousAt)
    (fun p hp => (hs p hp).2.1.continuousAt.continuousWithinAt)
    (fun p hp => (hs p hp).2.2.continuousAt.continuousWithinAt) (X r).bound.le hc
  have hl := uniform_mark hS hβ (fun p hp => (hs p hp).2.1) (fun p hp => (hc p hp).first)
  have hu := uniform_mark hS hβ (fun p hp => (hs p hp).2.2) (fun p hp => (hc p hp).last)

  filter_upwards [hx,hl,hu] with C hX hL hU
  have he (p) (hp : p ∈ s) :
      cutPeriod (P r).b 0 (p,m.left (P r) (nominalRates a f g r) p) = nativePeriod m P r false p ∧
      cutPeriod (P r).b 2 (p,m.right (P r) (nominalRates a f g r) p) = nativePeriod m P r true p :=
    hi p hp
  constructor
  · intro side
    cases side
    · exact hL.congr (fun _ hp => (he _ hp).1)
    · exact hU.congr (fun _ hp => (he _ hp).2)
  · intro p hp n hn
    rw [visitPeriod, Cut.tag_left (by omega), ← (he p hp).1]
    exact (hX p hp _ (h.rates r)).left n hn
  · intro p hp n
    rw [visitPeriod, Cut.tag_right (by omega), ← (he p hp).2]
    exact (hX p hp _ (h.rates r)).right n

theorem four_boxes (h : Room X δ D) :
    ∀ᶠ C : ℝ in atTop, ∀ r, EdgeBox X r δ C :=
  eventually_all.mpr (edge_box h)

end Kirchhoff.Weights.Old
