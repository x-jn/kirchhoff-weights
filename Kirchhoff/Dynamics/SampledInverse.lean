module

public import Kirchhoff.Slow.Grouping
public import Kirchhoff.Dynamics.MarkReturn

@[expose] public section

/-!
# Sampling a bilateral orbit in different local charts

The forcing for the flight starting at time `k` is pulled back through the
chart at time `k+1`. The model spaces can differ. Chart estimates are made
after fixing the detuning.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Kirchhoff.Bilateral

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma model_bound {C M u : ℝ} {x : E} {B : E ≃L[ℝ] H}
    (hC : 0 ≤ C) (hu : 0 ≤ u) (hB : ‖B.toContinuousLinearMap‖ ≤ C)
    (hx : u * ‖x‖ ≤ M) : u * ‖B x‖ ≤ C * M := by
  calc
    _ ≤ u * (C * ‖x‖) := mul_le_mul_of_nonneg_left
      ((B.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) hu
    _ = C * (u * ‖x‖) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hC

/-- Transport the full inhomogeneous equation through the time-dependent frames.
The input at time `n+1` uses frame `n+1`. The forcing costs the inverse
frame bound, while the recovered solution costs the forward bound. -/
theorem HasInverse.rechart {A : ℤ → E →L[ℝ] E} {D : ℤ → H →L[ℝ] H} {w : ℤ → ℝ} {C C' K : ℝ}
    (h : HasInverse A w K) (hw : ∀ n, 0 ≤ w n) (B : ℤ → E ≃L[ℝ] H)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hb : ∀ n, ‖(B n).toContinuousLinearMap‖ ≤ C)
    (hb' : ∀ n, ‖(B n).symm.toContinuousLinearMap‖ ≤ C')
    (hD : ∀ n p, B (n+1) (A n p) = D n (B n p)) :
    HasInverse D w (C * K * C') := by
  refine ⟨mul_nonneg (mul_nonneg hC h.nonneg) hC', ?_⟩
  intro y M hy
  let u (n : ℤ) := (B n).symm (y n)
  have hu (n : ℤ) : w n * ‖u n‖ ≤ C' * M := model_bound hC' (hw n) (hb' n) (hy n)
  obtain ⟨x,he,hx,huq⟩ := h.solve u (C' * M) hu
  refine ⟨fun n => B n (x n), ?_, ?_, ?_⟩
  · intro n
    dsimp only
    rw [he, map_add, hD]
    simp [u]
  · intro n
    rw [mul_assoc, mul_assoc]
    exact model_bound hC (hw n) (hb n) (hx n)
  · rintro z hz ⟨L,hL⟩
    have he' (n : ℤ) :
        (B (n+1)).symm (z (n+1)) = A n ((B n).symm (z n)) + u (n+1) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, map_add, hD, hz]
      simp [u]
    have hv := huq (fun n => (B n).symm (z n)) he'
      ⟨C' * L, fun n => model_bound hC' (hw n) (hb' n) (hL n)⟩
    funext n
    exact (B n).symm_apply_eq.mp (congrFun hv n)

omit [NormedSpace ℝ E] in
/-- A two-sided limit and a finite middle suffice for a uniform bound. -/
theorem bound_two_limits {v : ℤ → E} {l r : E}
    (hl : Tendsto v atBot (𝓝 l)) (hr : Tendsto v atTop (𝓝 r)) :
    ∃ C : ℝ, ∀ i, ‖v i‖ ≤ C := by
  obtain ⟨i,hi⟩ := eventually_atBot.mp (hl.norm.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨j,hj⟩ := eventually_atTop.mp (hr.norm.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp (((finite_Icc i j).image v).isBounded)
  refine ⟨max (‖l‖ + 1) (max (‖r‖ + 1) M), fun k => ?_⟩
  rcases le_total k i with hk|hk
  · exact (le_of_lt (hi k hk)).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rcases le_total j k with hjk|hjk
  · exact (le_of_lt (hj k hjk)).trans (le_max_left _ _)
  exact (hM _ ⟨k,⟨hk,hjk⟩,rfl⟩).trans (le_max_right _ _)

/-- The inverse estimates need only be uniform at fixed detuning. -/
theorem frame_bound [CompleteSpace E] {B : ℤ → E →L[ℝ] H} {l r : E →L[ℝ] H}
    (hl : Tendsto B atBot (𝓝 l)) (hr : Tendsto B atTop (𝓝 r))
    (hil : l.IsInvertible) (hir : r.IsInvertible) :
    ∃ C L : ℝ, (∀ n, ‖B n‖ ≤ C) ∧ (∀ n, ‖(B n).inverse‖ ≤ L) := by
  obtain ⟨C,hC⟩ := bound_two_limits hl hr
  obtain ⟨L,hL⟩ := bound_two_limits
    ((hil.contDiffAt_map_inverse (n := 1)).continuousAt.tendsto.comp hl)
    ((hir.contDiffAt_map_inverse (n := 1)).continuousAt.tendsto.comp hr)
  exact ⟨C,L,hC,hL⟩

variable {C L K R : ℝ} {N : ℕ} {F : ℤ → E → E} {G : ℤ → H → H} {y : ℤ → E}

/-- Transfer a nonlinear cocycle by local conjugacies, which can use
different source and target model spaces. -/
theorem inverse_of_germs (hy : ∀ i, y (i+1) = F i (y i))
    (hd : ∀ i, DifferentiableAt ℝ (F i) (y i))
    (ha : HasInverse (fun i => fderiv ℝ (F i) (y i)) (fun _ => 1) K)
    (χ : ℤ → E → H)
    (hχ : ∀ n, DifferentiableAt ℝ (χ n) (y n))
    (hi : ∀ n, (fderiv ℝ (χ n) (y n)).IsInvertible)
    (hb : ∀ n, ‖fderiv ℝ (χ n) (y n)‖ ≤ C)
    (hb' : ∀ n, ‖(fderiv ℝ (χ n) (y n)).inverse‖ ≤ L)
    (hg : ∀ n, DifferentiableAt ℝ (G n) (χ n (y n)))
    (he : ∀ n, G n ∘ χ n =ᶠ[𝓝 (y n)] χ (n+1) ∘ F n) :
    HasInverse (fun n => fderiv ℝ (G n) (χ n (y n))) (fun _ => 1) (C * K * L) := by
  have hB : ∀ n, ∃ e : E ≃L[ℝ] H, e.toContinuousLinearMap = fderiv ℝ (χ n) (y n) := hi
  choose B hB using hB
  refine ha.rechart (fun _ => zero_le_one) B
    ((norm_nonneg _).trans (hb 0)) ((norm_nonneg _).trans (hb' 0))
    (fun n => by rw [hB]; exact hb n) ?_ ?_
  · intro n
    rw [← ContinuousLinearMap.inverse_equiv, hB]
    exact hb' n
  · intro n p
    have hχ' : DifferentiableAt ℝ (χ (n+1)) (F n (y n)) := by
      rw [← hy]
      exact hχ _
    have h := (he n).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hg n) (hχ n), fderiv_comp _ hχ' (hd n), ← hy,
      ← hB, ← hB] at h
    exact DFunLike.congr_fun h.symm p

/-- Whole-period or central flights on an arbitrary sampling partition,
in any uniformly regular system of marked coordinates. -/
theorem sampled_rechart (s : Slow.Matching.Partition) (hy : ∀ i, y (i+1) = F i (y i))
    (hd : ∀ i, DifferentiableAt ℝ (F i) (y i))
    (ha : HasInverse (fun i => fderiv ℝ (F i) (y i)) (fun _ => 1) K)
    (hA : ∀ i, ‖fderiv ℝ (F i) (y i)‖ ≤ R) (hN : ∀ k, s.length k ≤ N)
    (χ : ℤ → E → H)
    (hχ : ∀ n, DifferentiableAt ℝ (χ n) (y (s.start n)))
    (hi : ∀ n, (fderiv ℝ (χ n) (y (s.start n))).IsInvertible)
    (hb : ∀ n, ‖fderiv ℝ (χ n) (y (s.start n))‖ ≤ C)
    (hb' : ∀ n, ‖(fderiv ℝ (χ n) (y (s.start n))).inverse‖ ≤ L)
    (hg : ∀ n, DifferentiableAt ℝ (G n) (χ n (y (s.start n))))
    (he : ∀ n, G n ∘ χ n =ᶠ[𝓝 (y (s.start n))] χ (n+1) ∘ s.flights F n) :
    HasInverse (fun n => fderiv ℝ (G n) (χ n (y (s.start n)))) (fun _ => 1) (C * K * L) :=
  inverse_of_germs (y := fun n => y (s.start n)) (F := s.flights F) (s.flights_eq hy)
    (fun n => (s.grouped_derivative hy hd n).differentiableAt)
    (s.sampled_inverse hy hd ha hA hN) χ hχ hi hb hb' hg he

end Kirchhoff.Bilateral

namespace Kirchhoff.Modal

open Slow.Matching Slow.Translated

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- Local exact physical flights, including any signs already present in
the input and output section embeddings. -/
structure HitGerms (β : ℝ) (h : ι → ℝ) (F : ℤ → E → E) (y : ℤ → E)
    (X : ℤ → E → State ι) (τ : ℤ → E → ℝ) : Prop where
  advances : ∀ i, y (i+1) = F i (y i)
  continuous : ∀ i, ContinuousAt (F i) (y i)
  duration : ∀ i, ContinuousAt (τ i) (y i)
  germ : ∀ i, ∀ᶠ w in 𝓝 (y i), flow β h (X i w) (τ i w) = X (i+1) (F i w)

namespace HitGerms

variable {β : ℝ} {h : ι → ℝ} {F : ℤ → E → E} {y : ℤ → E}
    {X : ℤ → E → State ι} {τ : ℤ → E → ℝ}

/-- Duration as a function of the *initial* state of the sampled flight. -/
def time (s : Partition) (F : ℤ → E → E) (τ : ℤ → E → ℝ) (k : ℤ) (w : E) : ℝ :=
  ∑ j ∈ Finset.range (s.length k),
    τ (s.start k + j) (prefixMap (fun i => F (s.start k + i)) j w)

theorem time_eq (a : HitGerms β h F y X τ) (s : Partition) (k : ℤ) :
    time s F τ k (y (s.start k)) =
      ∑ j ∈ Finset.range (s.length k), τ (s.start k + j) (y (s.start k + j)) := by
  unfold time
  exact Finset.sum_congr rfl fun j _ => by rw [s.flight_to a.advances]

theorem prefix_continuous (a : HitGerms β h F y X τ) (s : Partition) (k : ℤ) (n : ℕ) :
    ContinuousAt (prefixMap (fun i => F (s.start k + i)) n) (y (s.start k)) := by
  induction n with
  | zero => exact continuousAt_id
  | succ n ih =>
    rw [prefixMap]
    exact ContinuousAt.comp (by rw [s.flight_to a.advances]; exact a.continuous _) ih

theorem time_continuous (a : HitGerms β h F y X τ) (s : Partition) (k : ℤ) :
    ContinuousAt (time s F τ k) (y (s.start k)) := by
  unfold time
  generalize s.length k = n
  induction n with
  | zero => simp; exact continuousAt_const
  | succ j ih =>
    simp only [Finset.sum_range_succ]
    apply ih.add
    exact ContinuousAt.comp (f := prefixMap (fun i => F (s.start k + i)) j)
      (g := τ (s.start k + j)) (by rw [s.flight_to a.advances]; exact a.duration _)
      (a.prefix_continuous s k j)

theorem prefix_germ (a : HitGerms β h F y X τ) (s : Partition) (k : ℤ) (n : ℕ) :
    ∀ᶠ w in 𝓝 (y (s.start k)), flow β h (X (s.start k) w)
      (∑ j ∈ Finset.range n, τ (s.start k + j)
        (prefixMap (fun i => F (s.start k + i)) j w)) =
      X (s.start k + n) (prefixMap (fun i => F (s.start k + i)) n w) := by
  induction n with
  | zero => simp [prefixMap, flow_zero]
  | succ n ih =>
    have ht := (a.prefix_continuous s k n).tendsto
    rw [s.flight_to a.advances] at ht
    filter_upwards [ih, ht.eventually (a.germ _)] with w hw hh
    rw [Finset.sum_range_succ, flow_add, hw, hh, Nat.cast_succ, ← add_assoc]
    rfl

/-- Both flight times and nonlinear germs compose over the entire block. -/
theorem grouped (a : HitGerms β h F y X τ) (s : Partition) :
    HitGerms β h (s.flights F) (y ∘ s.start) (X ∘ s.start) (time s F τ) := by
  refine ⟨s.flights_eq a.advances, fun k => a.prefix_continuous s k _,
    a.time_continuous s, fun k => ?_⟩
  have hhit := a.prefix_germ s k (s.length k)
  rw [s.at_end] at hhit
  exact hhit

end HitGerms
end Kirchhoff.Modal
