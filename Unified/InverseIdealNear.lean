module

public import Unified.InverseIdealGate

@[expose] public section

/-!
# Selecting the exact branch time from a common gate

All three event maps are evaluated on open domains. Compactness of
the visits supplies one positive parameter and coordinate radius.
Once the source is in its domain, the zero in the gate is necessarily
the event selected by that branch, including on the flight.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Ideal

open Modal Modal.Mark Cascade Cascade.Cut Cascade.ReturnResidual
open Weights.Old Damping.Arcs Set Metric BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {L : Type} [DecidableEq L] {A : Finset L}
    {H D T δ d ν t : ℝ} {η : L → ℝ} {y w : L → ℝ → ℝ}
    {e : ι ≃ ↥A} {u : Axis r ≃ Axis k} {b : Cut r k}
    {n : ℤ} {p p' : Base ι} {x : ℤ →ᵇ Coords r} {z : Coords r}

def Domain (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) (R : ℝ) :=
  ∀ n, ∀ p', ‖p'-p‖ ≤ R → ∀ z, ‖z-x n‖ ≤ R → (p',z) ∈ b.source (tag n)


open Filter
open scoped Topology

theorem small_common {J : Type*} [Finite J] {s : J → ℝ} (h : ∀ j, 0 < s j) :
    ∃ r : ℝ, 0 < r ∧ ∀ j, r ≤ s j := by
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, r ≤ s j :=
    eventually_all.mpr fun j => (ge_mem_nhds (h j)).filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and hr).exists

theorem finite_domain {J : Type} [Finite J] {ι : J → Type} [∀ j,Fintype (ι j)]
    [∀ j,DecidableEq (ι j)] {r k : ∀ j, ι j} {b : ∀ j, Cut (r j) (k j)}
    {p : ∀ j, Base (ι j)} {x : ∀ j, ℤ →ᵇ Coords (r j)}
    (hin : ∀ j i, visits (p j) (x j) i ⊆ (b j).source i) :
    ∃ R : ℝ, 0 < R ∧ ∀ j, Domain (b j) (p j) (x j) R := by
  choose r hr hsub using fun z : J × Fin 3 =>
    (compact_visits (p z.1) (x z.1) z.2).exists_cthickening_subset_open
      ((b z.1).open_source z.2) (hin _ _)
  obtain ⟨R,hR,hsmall⟩ := small_common hr
  refine ⟨R,hR,?_⟩
  intro j n q hq y hy
  apply hsub (j,tag n)
  apply closedBall_subset_cthickening (mem_visits (p j) (x j) n) (r (j,tag n))
  rw [mem_closedBall,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  exact (max_le hq hy).trans (hsmall _)


theorem branch_time (h : b.Windows p x D δ δ δ δ) (hδ : 0 < δ)
    (hz : (p',z) ∈ b.source (tag n))
    (ht : t ∈ Icc (cutTime b p x n - δ) (cutTime b p x n + δ))
    (hy : (Modal.flow p'.1.1 p'.2 (state b p' n z) t).1 (omitted r k (n+1)) = 0) :
    t = b.time (tag n) (p',z) := by
  unfold cutTime at ht
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · rw [tag_left hn] at hz ht ⊢
    rw [state,ite_eq_left hn.le,omitted,ite_eq_right (by omega : ¬ 0 < n+1)] at hy
    exact ((b.left.unique (p',z) hz.1 _
      ((h.left n hn (x n) (by simpa using hδ.le)).safe.window ht)).mp hy).symm
  · rw [state,ite_eq_left le_rfl] at hy
    exact ((b.fly.unique (p',z) hz.1 _
      ((h.middle (x 0) (by simpa using hδ.le)).safe.window ht)).mp hy).symm
  · rw [tag_right hn] at hz ht ⊢
    rw [state,ite_eq_right hn.not_ge,omitted,ite_eq_left (by omega : 0 < n+1)] at hy
    exact ((b.right.unique (b.target (p',z)) hz.1 _
      ((h.right n hn (x n) (by simpa using hδ.le)).safe.window ht)).mp hy).symm


theorem stopped_time (hf : b.frame = CutFrame.transport u)
    (he : ∀ j, η (e j).val = p'.2 j)
    (h : b.Windows p x D δ δ δ δ) (hδ : 0 < δ) (hd : d ≤ δ)
    (hz : (p',z) ∈ b.source (tag n))
    (hy : Bounded A p'.1.1 H T 0 0 η 0 y w)
    (hi : sample A y w 0 = Damping.Arcs.start (low e r k n) 1 p'.1.1 p'.1.2 (chart e u n z))
    (hs : Hit T (cutTime b p x n) d 1 ν (η (low e r k (n+1)).val)
      (y (low e r k (n+1)).val) (w (low e r k (n+1)).val) t) :
    t = b.time (tag n) (p',z) := by
  refine branch_time h hδ hz
    (Icc_subset_Icc (sub_le_sub_left hd _) (add_le_add_right hd _) (Ioo_subset_Icc_self hs.arrival)) ?_
  rw [← pull_flow hy he (pull_start hf hi) hs.mem]
  have hh := hs.zero
  rw [low_eq] at hh
  exact hh

end Kirchhoff.Unified.Stage.Ideal
