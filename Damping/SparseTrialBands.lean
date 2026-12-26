module

public import Damping.SparseTrial
public import Damping.SparseBands
public import Damping.SparseBox

@[expose] public section

/-!
# The incoming estimate for a measured physical trial

Inputs are the very trial used for the two remote product estimates,
the prepared near bands, the fixed period blocks and the products
fed to the simultaneous solve. The output uses precisely the transfer
and damping functions of the signed-clock reconstruction.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.EdgeTypes Kirchhoff.Cascade.Directions
open Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Cascade.MarkedFrames (Block)
open Kirchhoff.Weights.Phase Kirchhoff.Weights.Inverse
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive Kirchhoff.Unified.Stage.Restore
open Damping.Transfer.Modal (Trial Guide)
open Real

variable {σ : Type} {p M K W : ℕ} [NeZero p] {cl : Clock σ p M}
    {a R β A L : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ} {sign : ℕ → ℝ} {y : Run} {x : cl.Path}
    {Q : Set (ℝ × ℝ)} {X : Guide Label Q} {U : ℕ → ℝ}
    {C T m J Z ε κ Y r θ μ α τ : ℝ} {q : Constants}
    {left right : Periods (S (p := p) (σ := σ))}
    {bands : Bands cl.m S} {route : HalfStay.Route}

theorem tracked_of_trial
    (h : cl.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) sign x y)
    (ht : cl.Stopped a R ω sign y)
    (htrial : Trial (runTrace cl β ω γ y) X a R A L C T m J Z ε κ U cl.short cl.long cl.out cl.N)
    (hf : FrequencyBox a R β A L C ω γ U cl.short cl.long)
    (u : Uniform q a R α μ U cl.short cl.long K W)
    (hc : Transfer.Constants C T m J Y Z) (hp : Allowed cl.short cl.long W cl.out)
    (hb : Transfer.Budget a R α (max A L) C T m J Y Z r κ U cl.short cl.long W)
    (hk : Transfer.Width a L⁻¹ (max A L) Z r θ α K)
    (hA : Transfer.pastConst (2*Z) a L⁻¹ ≤ q.A) (hd : T ≤ q.d)
    (hl : ∀ k j, Block (left k j)) (hr : ∀ k j, Block (right k j))
    (hprep : Prepared route K) (hrate : PreparationRate route μ)
    (hbands : PreparedBands route cl.short cl.long (excess cl.short cl.long cl.out) K M
      (cl.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) y) q.B q.c τ μ)
    (hperiod : ∀ z : cl.Slot, z.future = false →
      route.U (cl.slotLabel z) (introEdge (cl.slotLabel z)) =
        ofPairOp (left (cl.m.kind z.edge) z.pair))
    (hprod : ∀ z : cl.Slot, z.future = false →
      z.product bands = travel (cl.transfer a R β ω (fun i => Real.sqrt β * γ (ω i)) y z)
        (pastStart cl.short cl.long (excess cl.short cl.long cl.out) K (cl.slotLabel z)) z.inner) :
    cl.TrackedPast q a R α μ U K W route left right bands
      (cl.transfer a R β ω (fun i => Real.sqrt β * γ (ω i)) y)
      (cl.exponentAt a R (fun i => Real.sqrt β * γ (ω i)) y) := by
  have hw := (hf.boxes M 0).schedule
  refine tracked_of_prepared (D := y.D) (g := fun i => γ (ω i)) u hp
    (funext (fun j => Nat.add_sub_of_le (hp j).1)) (hf.boxes M 0).upper
    (fun i _ => ⟨(hf.labels i).sign,(hf.labels i).ceiling⟩) hl hr hk.large hprep hrate hbands
    ?_ (fun j hj => (htrial.valid.times j hj).2.trans hd) hperiod hprod ?_
  · intro i _
    rw [reduced_eq_trace h ht]
    exact htrial.det hc hw hb (hf.labels i)
  intro i hi
  rw [u.decay] at hb hk ⊢
  exact (trial_past_products h ht htrial hc hw hp hb hk (hf.labels i) u.positive hi).mono
    (mul_le_mul_of_nonneg_right hA (exp_pos _).le)

end Damping.Sparse
