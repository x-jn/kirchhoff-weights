module

public import Kirchhoff.Slow.Continuation
public import Kirchhoff.Slow.SplitInverse

@[expose] public section

/-!
# Uniform inversion near a bounded coded orbit

The partial derivative of the sequence residual is a continuous family
of bounded operators. Inversion on this open set gives a single estimate
for all nearby parameters and all nearby paths. The cutoff used to form
the sequence residual is invisible on the closures of the visited sets.
-/

noncomputable section

open Filter Set BoundedContinuousFunction
open scoped ContDiff Topology

namespace Kirchhoff.Slow.Continuation

open Persistence

universe u v

variable {P E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : ℤ → E →L[ℝ] E} {K : ℝ}

/-- Recover uniform estimates and uniqueness for raw right hand sides. -/
theorem hasInverse_of_difference {D : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E)}
    (hD : ∀ u n, D u (n+1) = u (n+1) - A n (u n))
    (hi : D.IsInvertible) (hK : ‖D.inverse‖ ≤ K) :
    Bilateral.HasInverse A (fun _ => 1) K := by
  obtain ⟨e,rfl⟩ := hi
  rw [ContinuousLinearMap.inverse_equiv] at hK
  apply SplitInverse.hasInverse_of_equiv e.symm _ hK
  intro b n
  have h := hD (e.symm b) n
  change e (e.symm b) (n+1) = _ at h
  rw [e.apply_symm_apply] at h
  exact sub_eq_iff_eq_add'.mp h.symm

/-- A uniform bound for the inverse on a neighbourhood of a given operator. -/
theorem uniform_inverse_near [CompleteSpace E] {D : E →L[ℝ] E} (hi : D.IsInvertible) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ T in 𝓝 D, T.IsInvertible ∧ ‖T.inverse‖ ≤ L := by
  refine ⟨‖D.inverse‖ + 1, by positivity, ?_⟩
  have hc : ContinuousAt ContinuousLinearMap.inverse D :=
    (hi.contDiffAt_map_inverse (n := 1)).continuousAt
  have hop : ∀ᶠ T in 𝓝 D, T.IsInvertible := by
    obtain ⟨e,rfl⟩ := hi
    exact e.nhds
  exact hop.and ((hc.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h)

variable {I : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : I → Set (P × E)} {M : I → P × E → E} {c : ℤ → I}
    {p : P} {x : ℤ →ᵇ E}

/-- The derivative of each nonlinear step in its phase coordinate. -/
def matrices (M : I → P × E → E) (c : ℤ → I) (p : P) (x : ℤ →ᵇ E) (n : ℤ) :
    E →L[ℝ] E := fderiv ℝ (M (c n)) (p,x n) ∘L .inr ℝ P E

theorem matrices_apply (M : I → P × E → E) (c : ℤ → I) (p : P) (x : ℤ →ᵇ E)
    (n : ℤ) (v : E) :
    matrices M c p x n v = fderiv ℝ (M (c n)) (p,x n) (0,v) := rfl

variable [Fintype I] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

/-- The same branch domains accommodate the new closures, including
accumulation points of the two infinite tails. -/
theorem nearby_hits (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ U i) :
    ∀ᶠ w : P × (ℤ →ᵇ E) in 𝓝 (p,x), ∀ i,
      closure ((fun n => (w.1,w.2 n)) '' {n | c n = i}) ⊆ U i := by
  apply eventually_all.mpr
  intro i
  obtain ⟨δ,hδ,hd⟩ := (compact_hits p x c i).exists_cthickening_subset_open (hU i) (hsub i)
  filter_upwards [Metric.ball_mem_nhds (p,x) hδ] with w hw
  refine Subset.trans ?_ hd
  apply Subset.trans _ (Metric.closure_thickening_subset_cthickening δ _)
  apply closure_mono
  rintro _ ⟨n,hn,rfl⟩
  refine Metric.mem_thickening_iff.mpr ⟨(p,x n), subset_closure ⟨n,hn,rfl⟩,?_⟩
  rw [Prod.dist_eq]
  apply lt_of_le_of_lt (max_le_max le_rfl (dist_coe_le_dist n))
  simpa only [Metric.mem_ball, Prod.dist_eq] using hw

/-- Joint persistence of the bilateral inverse at nearby parameters and
paths. These paths need not themselves solve the nonlinear equations. -/
theorem inverse_local (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (U i))
    (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ U i)
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : Bilateral.HasInverse A (fun _ => 1) K) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ w : P × (ℤ →ᵇ E) in 𝓝 (p,x),
      (∀ i, closure ((fun n => (w.1,w.2 n)) '' {n | c n = i}) ⊆ U i) ∧
      Bilateral.HasInverse (matrices M c w.1 w.2) (fun _ => 1) L := by
  obtain ⟨N,hN,he⟩ := localize hM hU hsub
  have hN' (n : ℤ) (v : E) : fderiv ℝ (N (c n)) (p,x n) (0,v) = A n v := by
    rw [← (he.self_of_nhds n).2.fderiv_eq, hA]
  let D := fun w : P × (ℤ →ᵇ E) =>
    fderiv ℝ (S N hN c) w ∘L .inr ℝ P (ℤ →ᵇ E)
  have hc : ContinuousAt D (p,x) :=
    ((contDiff_S N hN c).contDiffAt.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have hd : (D (p,x)).IsInvertible := residual_partial hN hN' hi
  obtain ⟨L,hL,hb⟩ := uniform_inverse_near hd
  refine ⟨L,hL,?_⟩
  filter_upwards [hc.eventually hb, he, nearby_hits hU hsub] with w hw hNw hdom
  refine ⟨hdom, hasInverse_of_difference ?_ hw.1 hw.2⟩
  intro u n
  change fderiv ℝ (S N hN c) w (0,u) (n+1) = _
  rw [fderiv_S, add_sub_cancel_right, matrices_apply, (hNw n).2.fderiv_eq]

/-- A single continuation map satisfies the nonlinear equations and has
a uniformly invertible derivative recurrence throughout a neighbourhood.
Uniqueness is joint in the parameter and the bounded path. -/
theorem continue_inverse (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (U i))
    (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ U i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : Bilateral.HasInverse A (fun _ => 1) K) :
    ∃ f : P → (ℤ →ᵇ E), ∃ L : ℝ, 0 < L ∧ ContDiffAt ℝ ∞ f p ∧ f p = x ∧
      (∀ᶠ q in 𝓝 p, (∀ n, f q (n+1) = M (c n) (q,f q n)) ∧
        (∀ i, closure ((fun n => (q,f q n)) '' {n | c n = i}) ⊆ U i) ∧
        Bilateral.HasInverse (matrices M c q (f q)) (fun _ => 1) L) ∧
      ∀ᶠ w : P × (ℤ →ᵇ E) in 𝓝 (p,x),
        (∀ n, w.2 (n+1) = M (c n) (w.1,w.2 n)) ↔ f w.1 = w.2 := by
  obtain ⟨f,hf,h0,he,hu⟩ := continue_local hM hU hsub hx hA hi
  obtain ⟨L,hL,hb⟩ := inverse_local hM hU hsub hA hi
  have ht : Tendsto (fun q => (q,f q)) (𝓝 p) (𝓝 (p,x)) := by
    rw [← h0]
    exact tendsto_id.prodMk_nhds hf.continuousAt
  exact ⟨f,L,hL,hf,h0,he.and (ht.eventually hb),hu⟩

end Kirchhoff.Slow.Continuation
