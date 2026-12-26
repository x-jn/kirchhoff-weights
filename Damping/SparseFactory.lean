module

public import Damping.SparsePassage
public import Damping.SparseValid

@[expose] public section

/-!
# From measured crossings to a modal trial

All estimates use the same common time interval and the actual
root of the designated gate. In particular the lower bound on
successive durations follows from the left endpoint of that gate.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Transfer.Modal (Guide Trial)
open Finset

variable {σ : Type} {p M : ℕ} [NeZero p] {cl : Clock σ p M}
    {a R β α ε B L C T m J Z κ : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {sign U τ w speed : ℕ → ℝ} {box : cl.Box} {Y : box.box → Run}
    {Q : Set (ℝ × ℝ)} {X : Guide Label Q}

theorem valid_of_passage
    (hp : cl.Passage a R β ω (fun i => Real.sqrt β * γ (ω i)) sign (fun _ => T)
      τ w speed (fun t : box.box => t.val) Y)
    (hf : FrequencyBox a R β B L C ω γ U cl.short cl.long)
    (he : FourthBound a R α ε cl.short)
    (hanchor : box.Anchored)
    (hrad : ∀ b : cl.Slot, ∀ u : b.Local cl.N, box.rad b u =
      Damping.Waits.cutoff α cl.short (cl.slotLabel b).1)
    (hsign : ∀ j < cl.N, |sign j| = 1)
    (hE : ∀ j, box.E₀ j + box.energyRad j ≤ C)
    (hε : ε ∈ Set.Icc 0 1) (hsmall : C*ε ≤ 1)
    (hmargin : Damping.Arcs.boost C T * (Damping.Arcs.ceiling C * ε) ≤ 1)
    (t : box.box) (hm : ∀ j < cl.N, 0 ≤ cl.margin β t.val j) :
    (runTrace cl β ω γ (Y t)).Valid a R B L C T ε U cl.short cl.long cl.out cl.N := by
  refine runTrace_valid (hp.launch t) (hp.stop t) (cl.matches_box hanchor t)
    (cl.small_box t hrad) he (fun j _ => hf.at_node j) (fun j _ => congrFun (hp.time t) j)
    hsign hm ?_ hε hsmall hmargin
  intro j hj
  rw [cl.energyAt_eq t.val hj.le]
  let s : Fin (cl.N+1) := ⟨j, by omega⟩
  have hb := t.property.2.2.2.1 s
  rw [Real.norm_eq_abs] at hb
  change t.val.2.2 s ≤ C
  linarith only [(abs_le.mp hb).2,hE s]

omit [NeZero p] in
theorem trial_of_steps {y : Run}
    (hv : (runTrace cl β ω γ y).Valid a R B L C T ε U cl.short cl.long cl.out cl.N)
    (hx : ∀ j < cl.N, X.AtStep (runTrace cl β ω γ y) a R C J T m U cl.short cl.long cl.out cl.N j)
    (hl : ∀ j < cl.N, Z⁻¹ ≤ X.center j - X.width j)
    (ht : ∑ j ∈ range cl.N, X.error (radius a R U cl.short cl.long cl.out) j ≤ κ) :
    Trial (runTrace cl β ω γ y) X a R B L C T m J Z ε κ U cl.short cl.long cl.out cl.N :=
  ⟨hv,hx,fun j hj => (hl j hj).trans (hx j hj).actualHit.arrival.1.le,ht⟩

end Damping.Sparse
