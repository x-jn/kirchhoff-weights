module

public import Damping.SparseTrace
public import Damping.SparseRates
public import Damping.TransferProducts

@[expose] public section

/-!
# The product before the prepared return band

The lower endpoint can be zero. The estimate is uniform for every
label included in the support of the finite trial.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Weights.Phase
open Damping.Transfer.Modal (Trace Trial Guide)
open Real

variable {σ : Type} {p M K W : ℕ} [NeZero p] {cl : Clock σ p M}
    {a R β : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ} {sign : ℕ → ℝ} {y : Run} {x : cl.Path}
variable {Q : Set (ℝ × ℝ)} {X : Guide Label Q} {U : ℕ → ℝ}
    {b L C T m J Z ε κ Y B r θ μ c : ℝ} {i : Label}

theorem trial_past_products
    (h : cl.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) sign x y)
    (ht : cl.Stopped a R ω sign y)
    (htrial : Trial (runTrace cl β ω γ y) X a R b L C T m J Z ε κ U cl.short cl.long cl.out cl.N)
    (hc : Transfer.Constants C T m J Y Z) (hw : Schedule a R U cl.short cl.long)
    (hp : Allowed cl.short cl.long W cl.out)
    (hb : Transfer.Budget a R (μ/4) B C T m J Y Z r κ U cl.short cl.long W)
    (hk : Transfer.Width a c B Z r θ (μ/4) K)
    (hi : Transfer.Modal.Label a R β B c (ω i) γ U i.1) (hμ : 0 < μ)
    (hm : i ∈ support M) :
    ProductBound (cl.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) y i) 0
      (pastStart cl.short cl.long (excess cl.short cl.long cl.out) K i)
      (Transfer.pastConst (2*Z) a c * exp (μ/4/64 * cl.long (i.1-1))) := by
  rw [reduced_eq_trace h ht]
  refine htrial.past_products hc hw hp hb hk hi (by positivity) ?_ ?_
  · rw [pastStart,center_eq hp]
  refine (past_order _ _ _ (le_trans (by decide) hk.large) _).trans ?_
  rw [pastStop_eq hp]
  exact cl.strict.monotone (mem_support.mp hm).le

end Damping.Sparse
