module

public import Unified.BootstrapJump
public import Unified.BootstrapShot
public import Weights.InverseReferences

@[expose] public section

/-!
# The active reference table at the two moving scalar parameters

The frequencies may change between edges. The argument of the
reference table consists of the effective offset and energy. The
restriction to this plane preserves distances in the joint base.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Weights.Inverse Modal.Mark Cascade.UniformInverse
open Cascade.Cut (Base S)
open Cascade.Wiring (external external_other)
open Metric BoundedContinuousFunction

theorem base_distance {ι : Type} [Fintype ι] (ω : ι → ℝ) (q q' : ℝ × ℝ) :
    dist (q,ω) (q',ω) = dist q q' := by
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]

theorem base_mem {ι : Type} [Fintype ι] (ω : ι → ℝ)
    {q p : ℝ × ℝ} {d : ℝ} (hq : q ∈ closedBall p d) :
    (q,ω) ∈ closedBall (p,ω) d := by
  rwa [mem_closedBall,base_distance,← mem_closedBall]

variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {r : ∀ k, ι k} {I : ∀ k, S (r k)} {M : ℕ}
    {x : ∀ k, Base (ι k) → ℤ →ᵇ Coords (r k)}
    {l u : ∀ k, Base (ι k) → Coords (r k)}
    {ω : ∀ k, ι k → ℝ} {p : ℝ × ℝ} {d μ L α : ℝ}

def table (m : Layout K (Fin M)) (ω : ∀ k, ι k → ℝ)
    (x : ∀ k, Base (ι k) → ℤ →ᵇ Coords (r k)) :
    Bootstrap.Reference m (fun k => S (r k)) (ℝ × ℝ) :=
  fun e i q => x (m.kind e) (q,ω (m.kind e)) i.val


variable (m : Layout K (Fin M))

def commonEnds (m : Layout K (Fin M)) (I : ∀ k, S (r k))
    (ω : ∀ k, ι k → ℝ)
    (l u : ∀ k, Base (ι k) → Coords (r k)) (p : ℝ × ℝ) (d : ℝ) : Prop :=
  ∀ e f : Fin M, f.val = e.val+1 → ∀ q ∈ closedBall p d,
    u (m.kind e) (q,ω (m.kind e)) (I (m.kind e)) =
      l (m.kind f) (q,ω (m.kind f)) (I (m.kind f))

theorem table_estimates
    (ht : ∀ k, TailControl (x k) (l k) (u k) (p,ω k) d μ L)
    (hs : ∀ k, SupportedEnds (l k) (u k) (external I k) (p,ω k) d)
    (hc : commonEnds m I ω l u p d) (hL : 0 ≤ L) (hα : α ≤ μ) :
    Bootstrap.Regular (table m ω x) I α L (closedBall p d) ∧
    Bootstrap.ExternalSize (table m ω x) I μ L (closedBall p d) ∧
    Bootstrap.CommonMark (table m ω x) I μ L (closedBall p d) := by
  refine ⟨?_,?_,?_⟩
  · intro e i j q hq q' hq'
    have h := (ht (m.kind e)).movement (hs _) hL hα (base_mem _ hq) (base_mem _ hq') i.val j
    rw [← _root_.dist_eq_norm (q,ω (m.kind e)) (q',ω (m.kind e)),base_distance] at h
    exact h
  · intro e i j hj q hq
    exact (ht (m.kind e)).external_size (hs _) (base_mem _ hq)
      (external_other _ hj) i.val
  · intro e f hef q hq
    refine ⟨u (m.kind e) (q,ω (m.kind e)) (I (m.kind e)),?_,?_⟩
    · have h := ((ht (m.kind e)).size _ (base_mem _ hq)).future (m.right e)
      exact (norm_le_pi_norm _ (I (m.kind e))).trans h
    · rw [hc e f hef q hq]
      have h := ((ht (m.kind f)).size _ (base_mem _ hq)).past (m.left f)
      exact (norm_le_pi_norm _ (I (m.kind f))).trans h

end Kirchhoff.Unified.Stage
