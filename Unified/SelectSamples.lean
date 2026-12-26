module

public import Unified.SelectTail
public import Weights.PhaseSample
public import Weights.PhasePrepared

@[expose] public section

/-!
# Outgoing samples with chronological period matrices

Only one-step estimates occur in the hypothesis. The label, edge,
starting middle, proposed count, and the entire old path may vary
in the limiting family.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute
open Gevrey.MovingProduct Gevrey.MovingSpectrum Weights.Phase Filter Finset
open scoped Topology Classical

/-- A single elliptic proposal. The period array starts at the current
middle. The transfer array starts at the origin of the full path. -/
structure Trial where
  i : Label
  m : ℕ
  s : ℕ
  n : ℕ
  T : ℕ → Op
  P : ℕ → Op

namespace Trial

variable {ι : Type*} {l : Filter ι} {r : HalfStay.Route} {K : ℕ}
    {B q ε τ : ℝ} {X : ι → Trial} {δ : ι → ℝ}

def data (x : Trial) (r : HalfStay.Route) := r.data x.i (2*x.m)
def half (x : Trial) (r : HalfStay.Route) := sample (x.data r) x.T x.s x.n

theorem out (x : Trial) (r : HalfStay.Route) : (x.data r).out :=
  show (2*x.m) % 2 = 0 by omega

theorem period (x : Trial) (r : HalfStay.Route) : (x.data r).U = r.U x.i x.m := by
  change r.U x.i (halfMark (2*x.m)) = _
  rw [show halfMark (2*x.m) = x.m by unfold halfMark; omega]

theorem returns (x : Trial) (r : HalfStay.Route) :
    (x.half r).A = reverseOp x.T (x.s+x.n) := by
  change (if (x.data r).out then reverseOp x.T (x.s+x.n) else shift x.T x.s) = _
  rw [ite_eq_left (x.out r)]

/-- In the depth coordinate k the chronological return at the cut
corresponds to k = 0. Its reference matrix is an inverse. -/
structure Regular (x : Trial) (r : HalfStay.Route) (K : ℕ) (B q δ : ℝ) : Prop where
  mem : x.m ∈ bands K x.i
  ell : ¬ r.H x.i x.m
  det : ∀ k < x.n, (x.T (x.s+x.n-(k+1))).det = 1
  unit : ∀ j < x.n, (x.P j).det = 1
  close : ∀ k < x.n, ‖x.T (x.s+x.n-(k+1)) - adjugate (r.A x.i (2*x.m) k)‖ ≤ δ
  flight : ‖x.T (x.s+x.n) - r.flight x.i x.m‖ ≤ δ
  near : ∀ j < x.n, ‖x.P j - r.U x.i x.m‖ ≤ δ
  tail : ∀ k < x.n, ‖x.T (x.s+x.n-(k+1)) - x.P (x.n-(k+1))‖ ≤ B * q^k
  tv : variation x.P 0 x.n ≤ δ

def Accurate (x : Trial) (r : HalfStay.Route) (ε τ : ℝ) : Prop :=
  (∀ j < x.n, |Elliptic.angle (x.P j) - Elliptic.angle (r.U x.i x.m)| ≤ τ) ∧
    ‖r.model.D x.i (2*x.m) * Elliptic.turn (Elliptic.J (r.U x.i x.m))
      (accumulated (fun j => Elliptic.angle (x.P j)) x.n) -
        segment x.T x.s (x.n+1)‖ ≤ ε

theorem tails (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1)
    (h : ∀ a, (X a).Regular r K B q (δ a)) :
    Tail l (fun a => (X a).n) (fun a => ((X a).half r).A)
      (fun a => reverseOp (X a).P (X a).n) := by
  refine geometric_tail hB hq hu (Eventually.of_forall ?_)
  intro a k hk
  rw [returns,reverseOp,reverseOp,norm_adjugate_sub]
  exact (h a).tail _ hk

theorem samples (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1)
    (h : ∀ a, (X a).Regular r K B q (δ a)) (hd : Tendsto δ l (𝓝 0))
    (hn : Tendsto (fun a => (X a).n) l atTop) :
    Samples l r K (fun a => (X a).i) (fun a => 2*(X a).m)
      (fun a => (X a).s) (fun a => (X a).n) (fun a => (X a).T) := by
  refine ⟨fun a => ?_,hn,Eventually.of_forall ?_,?_,?_,?_⟩
  · rw [show 2*(X a).m/2 = (X a).m by omega]
    exact (h a).mem
  · intro a k hk
    change (((X a).half r).A k).det = 1
    rw [returns,reverseOp,det_adjugate]
    exact (h a).det _ hk
  · intro t ht
    filter_upwards [hd.eventually (ge_mem_nhds ht)] with a ha k hk
    change ‖((X a).half r).A k - r.A (X a).i (2*(X a).m) k‖ ≤ _
    rw [returns,reverseOp,← norm_adjugate,adjugate_sub,adjugate_adjugate]
    exact ((h a).close k hk).trans ha
  · intro t ht
    filter_upwards [hd.eventually (ge_mem_nhds ht)] with a ha _
    rw [show 2*(X a).m/2 = (X a).m by omega]
    exact (h a).flight.trans ha
  · apply (tails (l := l) hB hq hu h).variation_limit
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ => sum_nonneg fun _ _ => norm_nonneg _) ?_
    intro a
    exact (variation_reverse (X a).P (X a).n).le.trans (h a).tv

end Trial
end Kirchhoff.Unified.Select
