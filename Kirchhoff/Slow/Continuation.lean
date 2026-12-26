module

public import Kirchhoff.Slow.LocalExtension
public import Mathlib.Topology.MetricSpace.Thickening
public import Kirchhoff.Slow.Persistence
public import Kirchhoff.Dynamics.LinearInverse
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

/-!
# Hyperbolic continuation on a fixed code

A single Banach-space implicit equation gives the continuation of the
entire bounded orbit at fixed positive detuning. The alphabet is finite.
The unknown is a bounded sequence of section coordinates. The derivative
in this unknown is the bilateral difference operator. The same argument
with a free inhomogeneous term gives the nonlinear response to an impulse.
-/

noncomputable section

open Set Filter Topology BoundedContinuousFunction
open scoped ContDiff

namespace Kirchhoff.Slow.Continuation

open Persistence

universe u v

variable {I : Type v} {P E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : ℤ → E →L[ℝ] E} {K : ℝ}

/-- A bounded operator with these difference rows has a two-sided inverse. -/
theorem difference_isInvertible {D : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E)}
    (hD : ∀ u n, D u (n+1) = u (n+1) - A n (u n))
    (hi : Bilateral.HasInverse A (fun _ => 1) K) : D.IsInvertible := by
  obtain ⟨T,_,hT⟩ := hi.operator
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := T)
  · apply ContinuousLinearMap.ext
    intro y
    apply BoundedContinuousFunction.ext
    intro n
    obtain ⟨k,rfl⟩ : ∃ k : ℤ, n = k + 1 := ⟨n-1, (sub_add_cancel n 1).symm⟩
    change D (T y) (k+1) = y (k+1)
    rw [hD, hT, add_sub_cancel_left]
  · apply ContinuousLinearMap.ext
    intro x
    change T (D x) = x
    apply sub_eq_zero.mp
    apply hi.kernel_bounded
    intro n
    rw [sub_apply, sub_apply, hT, hD, map_sub]
    abel

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
  {M : I → P × E → E} {c : ℤ → I} {p : P} {x : ℤ →ᵇ E}

theorem residual_iff (hM : ∀ i, ContDiff ℝ ∞ (M i)) (c : ℤ → I)
    (w : P × (ℤ →ᵇ E)) (y : ℤ →ᵇ E) :
    S M hM c w = y ↔ ∀ n, w.2 (n+1) = M (c n) (w.1,w.2 n) + y (n+1) := by
  constructor
  · intro h n
    have he := congrArg (fun z : ℤ →ᵇ E => z (n+1)) h
    simp only [S_apply, add_sub_cancel_right] at he
    exact sub_eq_iff_eq_add'.mp he
  · intro h
    apply BoundedContinuousFunction.ext
    intro n
    obtain ⟨k,rfl⟩ : ∃ k : ℤ, n = k + 1 := ⟨n-1, (sub_add_cancel n 1).symm⟩
    rw [S_apply, add_sub_cancel_right, h, add_sub_cancel_left]

theorem residual_zero (hM : ∀ i, ContDiff ℝ ∞ (M i)) (c : ℤ → I)
    (w : P × (ℤ →ᵇ E)) :
    S M hM c w = 0 ↔ ∀ n, w.2 (n+1) = M (c n) (w.1,w.2 n) := by
  simpa using residual_iff hM c w 0

theorem residual_partial (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : Bilateral.HasInverse A (fun _ => 1) K) :
    (fderiv ℝ (S M hM c) (p,x) ∘L .inr ℝ P (ℤ →ᵇ E)).IsInvertible := by
  apply difference_isInvertible _ hi
  intro u n
  change fderiv ℝ (S M hM c) (p,x) (0,u) (n+1) = _
  rw [fderiv_S, add_sub_cancel_right]
  simp only [hA]

/-- The parameter may vary independently in a neighborhood of the chosen
point. The final equivalence is a joint uniqueness statement. -/
theorem continue_orbit (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : Bilateral.HasInverse A (fun _ => 1) K) :
    ∃ f : P → (ℤ →ᵇ E), ContDiffAt ℝ ∞ f p ∧ f p = x ∧
      (∀ᶠ q in 𝓝 p, ∀ n : ℤ, f q (n+1) = M (c n) (q,f q n)) ∧
      ∀ᶠ w : P × (ℤ →ᵇ E) in 𝓝 (p,x),
        (∀ n : ℤ, w.2 (n+1) = M (c n) (w.1,w.2 n)) ↔ f w.1 = w.2 := by
  have hd : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hs := (contDiff_S M hM c).contDiffAt (x := (p,x))
  have hI := residual_partial hM hA hi
  have he := (residual_zero hM c (p,x)).mpr hx
  refine ⟨hs.implicitFunction hd hI, hs.contDiffAt_implicitFunction hd hI,
    hs.implicitFunction_apply_self hd hI, ?_, ?_⟩
  · simpa only [he, residual_zero] using hs.eventually_apply_implicitFunction hd hI
  · simpa only [he, residual_zero] using hs.eventually_apply_eq_iff_implicitFunction hd hI

/-- Perturb every row by a bounded defect. Its derivative at zero is a
right inverse of the linear difference operator, including for impulses. -/
theorem forcing (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : Bilateral.HasInverse A (fun _ => 1) K) :
    ∃ f : (ℤ →ᵇ E) → (ℤ →ᵇ E), ContDiffAt ℝ ∞ f 0 ∧ f 0 = x ∧
      (∀ᶠ y in 𝓝 0, ∀ n : ℤ, f y (n+1) = M (c n) (p,f y n) + y (n+1)) ∧
      ∀ v n, fderiv ℝ f 0 v (n+1) = A n (fderiv ℝ f 0 v n) + v (n+1) := by
  have hd : (∞ : ℕ∞ω) ≠ 0 := by simp
  let R : (ℤ →ᵇ E) × (ℤ →ᵇ E) → (ℤ →ᵇ E) := fun w => S M hM c (p,w.2) - w.1
  have hs := contDiff_S M hM c
  have hR : ContDiffAt ℝ ∞ R (0,x) :=
    ((hs.comp (contDiff_const.prodMk contDiff_snd)).sub contDiff_fst).contDiffAt
  have hI : (fderiv ℝ R (0,x) ∘L .inr ℝ (ℤ →ᵇ E) (ℤ →ᵇ E)).IsInvertible := by
    have h₁ := (hR.differentiableAt hd).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (0 : ℤ →ᵇ E) x)
    have h₂ := (hs.differentiable hd (p,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right p x)
    have he : (R ∘ fun u => (0,u)) = (S M hM c ∘ fun u => (p,u)) := by
      funext u
      simp [R]
    rw [he] at h₁
    rw [h₁.unique h₂]
    exact residual_partial hM hA hi
  have hz : R (0,x) = 0 := sub_eq_zero.mpr ((residual_zero _ _ _).mpr hx)
  let f := hR.implicitFunction hd hI
  have hf : ContDiffAt ℝ ∞ f 0 := hR.contDiffAt_implicitFunction hd hI
  have h0 : f 0 = x := hR.implicitFunction_apply_self hd hI
  have he : (fun y => S M hM c (p,f y)) =ᶠ[𝓝 0] id := by
    filter_upwards [hR.eventually_apply_implicitFunction hd hI] with y hy
    rw [hz] at hy
    exact sub_eq_zero.mp hy
  refine ⟨f,hf,h0,?_,?_⟩
  · exact he.mono fun y hy => (residual_iff _ _ _ _).mp hy
  · intro v n
    have ha := (hf.differentiableAt hd).hasFDerivAt
    have hb := (hs.differentiable hd (p,f 0)).hasFDerivAt.comp 0
      ((hasFDerivAt_const p 0).prodMk ha)
    have hc := (hb.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (0 : ℤ →ᵇ E))
    have hm := congrArg (fun g : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E) => (g v) (n+1)) hc
    change fderiv ℝ (S M hM c) (p,f 0) (0,fderiv ℝ f 0 v) (n+1) = v (n+1) at hm
    rw [h0, fderiv_S, add_sub_cancel_right] at hm
    simp only [hA] at hm
    exact sub_eq_iff_eq_add'.mp hm

/-! ## Local section maps -/

variable {U : I → Set (P × E)}

omit [Fintype I] in
theorem compact_hits (p : P) (x : ℤ →ᵇ E) (c : ℤ → I) (i : I) :
    IsCompact (closure ((fun n => (p,x n)) '' {n | c n = i})) := by
  apply (isCompact_closedBall (0 : P × E) (max ‖p‖ ‖x‖)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  rintro _ ⟨n,_,rfl⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le_max le_rfl (x.norm_coe_le_norm n)

theorem localize (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (U i))
    (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ U i) :
    ∃ N : I → P × E → E, (∀ i, ContDiff ℝ ∞ (N i)) ∧
      ∀ᶠ w : P × (ℤ →ᵇ E) in 𝓝 (p,x), ∀ n,
        (w.1,w.2 n) ∈ U (c n) ∧ M (c n) =ᶠ[𝓝 (w.1,w.2 n)] N (c n) := by
  choose N hN he using fun i =>
    exists_contDiff_extension (compact_hits p x c i) (hU i) (hsub i) (hM i)
  refine ⟨N,hN,?_⟩
  have ht : ∀ᶠ w : P × (ℤ →ᵇ E) in 𝓝 (p,x), ∀ i n, c n = i →
      (w.1,w.2 n) ∈ U i ∧ M i =ᶠ[𝓝 (w.1,w.2 n)] N i := by
    apply eventually_all.mpr
    intro i
    let T := U i ∩ interior {y | M i y = N i y}
    have ht : closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ T :=
      fun y hy => ⟨hsub i hy, mem_interior_iff_mem_nhds.mpr (he i y hy)⟩
    obtain ⟨δ,hδ,hth⟩ := (compact_hits p x c i).exists_thickening_subset_open
      ((hU i).inter isOpen_interior) ht
    filter_upwards [Metric.ball_mem_nhds (p,x) hδ] with w hw n hn
    have hdist : dist (w.1,w.2 n) (p,x n) < δ := by
      rw [Prod.dist_eq]
      apply lt_of_le_of_lt (max_le_max le_rfl (dist_coe_le_dist n))
      simpa only [Metric.mem_ball, Prod.dist_eq] using hw
    have hm := hth (Metric.mem_thickening_iff.mpr
      ⟨(p,x n), subset_closure ⟨n,hn,rfl⟩, hdist⟩)
    exact ⟨hm.1,mem_interior_iff_mem_nhds.mp hm.2⟩
  exact ht.mono fun _ hw n => hw _ n rfl

theorem continue_local (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (U i))
    (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ U i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : Bilateral.HasInverse A (fun _ => 1) K) :
    ∃ f : P → (ℤ →ᵇ E), ContDiffAt ℝ ∞ f p ∧ f p = x ∧
      (∀ᶠ q in 𝓝 p, ∀ n : ℤ, f q (n+1) = M (c n) (q,f q n)) ∧
      ∀ᶠ w : P × (ℤ →ᵇ E) in 𝓝 (p,x),
        (∀ n : ℤ, w.2 (n+1) = M (c n) (w.1,w.2 n)) ↔ f w.1 = w.2 := by
  obtain ⟨N,hN,he⟩ := localize hM hU hsub
  have hxN : ∀ n, x (n+1) = N (c n) (p,x n) :=
    fun n => (hx n).trans (he.self_of_nhds n).2.self_of_nhds
  have haN : ∀ n v, fderiv ℝ (N (c n)) (p,x n) (0,v) = A n v := by
    intro n v
    rw [← (he.self_of_nhds n).2.fderiv_eq, hA]
  obtain ⟨f,hf,h0,hr,hu⟩ := continue_orbit hN hxN haN hi
  have hcont : Tendsto (fun q => (q,f q)) (𝓝 p) (𝓝 (p,x)) := by
    rw [← h0]
    exact tendsto_id.prodMk_nhds hf.continuousAt
  refine ⟨f,hf,h0,?_,?_⟩
  · filter_upwards [hcont.eventually he, hr] with q hq hq' n
    exact (hq' n).trans (hq n).2.self_of_nhds.symm
  · filter_upwards [he, hu] with w hw huw
    rw [← huw]
    exact forall_congr' (fun n => by rw [(hw n).2.self_of_nhds])

theorem forcing_local (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (U i))
    (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ U i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : Bilateral.HasInverse A (fun _ => 1) K) :
    ∃ f : (ℤ →ᵇ E) → (ℤ →ᵇ E), ContDiffAt ℝ ∞ f 0 ∧ f 0 = x ∧
      (∀ᶠ y in 𝓝 0, ∀ n : ℤ, f y (n+1) = M (c n) (p,f y n) + y (n+1)) ∧
      ∀ v n, fderiv ℝ f 0 v (n+1) = A n (fderiv ℝ f 0 v n) + v (n+1) := by
  obtain ⟨N,hN,he⟩ := localize hM hU hsub
  have hxN : ∀ n, x (n+1) = N (c n) (p,x n) :=
    fun n => (hx n).trans (he.self_of_nhds n).2.self_of_nhds
  have haN : ∀ n v, fderiv ℝ (N (c n)) (p,x n) (0,v) = A n v := by
    intro n v
    rw [← (he.self_of_nhds n).2.fderiv_eq, hA]
  obtain ⟨f,hf,h0,hr,hd⟩ := forcing hN hxN haN hi
  have hcont : Tendsto (fun q => (p,f q)) (𝓝 0) (𝓝 (p,x)) := by
    rw [← h0]
    exact tendsto_const_nhds.prodMk_nhds hf.continuousAt
  refine ⟨f,hf,h0,?_,hd⟩
  filter_upwards [hcont.eventually he, hr] with q hq hq' n
  exact (hq' n).trans (congrArg (· + q (n+1)) (hq n).2.self_of_nhds.symm)

end Kirchhoff.Slow.Continuation
