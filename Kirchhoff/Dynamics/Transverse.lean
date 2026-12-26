module

public import Kirchhoff.Dynamics.Hyperbolic
public import Kirchhoff.Dynamics.LinearInverse
public import Kirchhoff.Slow.Continuation
public import Mathlib.Topology.Instances.Int
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

noncomputable section
open Filter Topology Metric BoundedContinuousFunction
open scoped ContDiff
namespace Kirchhoff.Transverse
open Hyperbolic Bilateral

/-!
# Nonlinear transverse traces at a marked return

Solve the bilateral recurrence with one jump. On each side of the jump
the path solves the original equations. Its right value and left value
are two smooth functions of the jump parameter. Their derivatives are
the two traces of the linear impulse response. Exponential estimates
identify the resulting curves with branches asymptotic to the original
orbit in the required time directions.
-/

abbrev Path := ℤ →ᵇ Plane

/-- A smooth family of bounded paths with the stated tangent at the mark. -/
def Curve (x : Path) (k : ℤ) (v : Plane) (q : ℝ → Path) : Prop :=
  ContDiffAt ℝ ∞ q 0 ∧ q 0 = x ∧ HasDerivAt (fun t => q t k) v 0

/-- A curve of initial points with genuine forward iterates on the given
branches, exponentially asymptotic to the reference orbit. -/
def StableArc (F : ℤ → Plane → Plane) (x : Path) (k : ℤ) (r : ℝ) (s : Plane) : Prop :=
  ∃ q : ℝ → Path, Curve x k s q ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
    (∀ n : ℤ, k ≤ n → q t (n+1) = F n (q t n)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, k ≤ n →
      ‖q t n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|)

/-- A curve of terminal points with genuine backward iterates. The endpoint
itself is the left trace at the jump. -/
def UnstableArc (F : ℤ → Plane → Plane) (x : Path) (k : ℤ) (r : ℝ) (u : Plane) : Prop :=
  ∃ q : ℝ → Path, Curve x k u q ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
    (∀ n : ℤ, n < k → q t (n+1) = F n (q t n)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, n < k →
      ‖q t n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|)

/-- Two transverse nonlinear arcs through the same point of the same orbit. -/
def Crosses (F : ℤ → Plane → Plane) (x : Path) (k : ℤ) : Prop :=
  (∀ n : ℤ, x (n+1) = F n (x n)) ∧
    ∃ r : ℝ, 0 < r ∧ ∃ s u : Plane, wedge s u = 1 ∧
      StableArc F x k r s ∧ UnstableArc F x k r u

variable {F G : ℤ → Plane → Plane} {x : Path} {k : ℤ} {r : ℝ} {v : Plane}

theorem Curve.near {q : ℝ → Path} (h : Curve x k v q) :
    Tendsto q (𝓝 0) (𝓝 x) := by
  rw [← h.2.1]
  exact h.1.continuousAt

theorem Curve.regular {q : ℝ → Path} (h : Curve x k v q) :
    ∃ U ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ 1 (fun t => q t k) U := by
  have hq : ContDiffAt ℝ ∞ (fun t => q t k) 0 :=
    (evalCLM ℝ k : Path →L[ℝ] Plane).contDiff.contDiffAt.comp 0 h.1
  exact hq.contDiffOn (by simp) (by simp)

private theorem tail_limit {l : Filter ℤ} {y : Path} {C : ℝ}
    (hr : 0 < r) (ht : Tendsto (fun n : ℤ => |(n : ℝ) - k|) l atTop)
    (hc : ∀ᶠ n : ℤ in l, ‖y n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|)) :
    Tendsto (fun n => y n - x n) l (𝓝 0) := by
  have ht' := Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_neg_of_pos hr))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hc
  simpa only [Function.comp_def, mul_zero] using ht'.const_mul C

theorem StableArc.approach (h : StableArc F x k r v) (hr : 0 < r) :
    ∃ q : ℝ → Path, Curve x k v q ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ n : ℤ, k ≤ n → q t (n+1) = F n (q t n)) ∧
      Tendsto (fun n => q t n - x n) atTop (𝓝 0) := by
  obtain ⟨q, hq, he⟩ := h
  refine ⟨q, hq, ?_⟩
  filter_upwards [he] with t ht
  obtain ⟨hz, C, _, hc⟩ := ht
  refine ⟨hz, tail_limit hr ?_ ((eventually_ge_atTop k).mono hc)⟩
  apply Filter.tendsto_atTop.mpr
  intro a
  obtain ⟨m, hm⟩ := exists_int_gt (a + k)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
  exact le_trans (by linarith) (le_abs_self _)

theorem UnstableArc.approach (h : UnstableArc F x k r v) (hr : 0 < r) :
    ∃ q : ℝ → Path, Curve x k v q ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ n : ℤ, n < k → q t (n+1) = F n (q t n)) ∧
      Tendsto (fun n => q t n - x n) atBot (𝓝 0) := by
  obtain ⟨q, hq, he⟩ := h
  refine ⟨q, hq, ?_⟩
  filter_upwards [he] with t ht
  obtain ⟨hz, C, _, hc⟩ := ht
  refine ⟨hz, tail_limit hr ?_ ((eventually_lt_atBot k).mono hc)⟩
  apply Filter.tendsto_atTop.mpr
  intro a
  obtain ⟨m, hm⟩ := exists_int_gt (a - k)
  filter_upwards [eventually_le_atBot (-m)] with n hn
  have hn' : (n : ℝ) ≤ -m := by exact_mod_cast hn
  exact le_trans (by linarith) (neg_le_abs _)


/-- A local extension of the return maps does not alter the conclusion.
The equality hypothesis concerns one uniform neighborhood in path space. -/
theorem Crosses.congr (h : Crosses F x k)
    (he : ∀ᶠ y : Path in 𝓝 x, ∀ n, F n (y n) = G n (y n)) : Crosses G x k := by
  obtain ⟨hx, r, hr, s, u, hw, ⟨q, hq, hqs⟩, ⟨w, hw', hwu⟩⟩ := h
  refine ⟨fun n => (hx n).trans (he.self_of_nhds n), r, hr, s, u, hw,
    ⟨q, hq, ?_⟩, ⟨w, hw', ?_⟩⟩
  · filter_upwards [hqs, hq.near.eventually he] with t ht ht'
    exact ⟨fun n hn => (ht.1 n hn).trans (ht' n), ht.2⟩
  · filter_upwards [hwu, hw'.near.eventually he] with t ht ht'
    exact ⟨fun n hn => (ht.1 n hn).trans (ht' n), ht.2⟩

/-- The two arcs inherit the asymptotic states of the reference connection. -/
theorem Crosses.asymptotic (h : Crosses F x k) {l r : ℤ → Plane}
    (hl : Tendsto (fun n => x n - l n) atBot (𝓝 0))
    (hr : Tendsto (fun n => x n - r n) atTop (𝓝 0)) :
    ∃ (s u : Plane) (q w : ℝ → Path), wedge s u = 1 ∧ Curve x k s q ∧ Curve x k u w ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        (∀ n : ℤ, k ≤ n → q t (n+1) = F n (q t n)) ∧
        (∀ n : ℤ, n < k → w t (n+1) = F n (w t n)) ∧
        Tendsto (fun n => q t n - r n) atTop (𝓝 0) ∧
        Tendsto (fun n => w t n - l n) atBot (𝓝 0) := by
  obtain ⟨_, ρ, hρ, s, u, he, hs, hu⟩ := h
  obtain ⟨q, hq, hqs⟩ := hs.approach hρ
  obtain ⟨w, hw, hwu⟩ := hu.approach hρ
  refine ⟨s, u, q, w, he, hq, hw, ?_⟩
  filter_upwards [hqs, hwu] with t hqt hwt
  exact ⟨hqt.1, hwt.1, by simpa using hqt.2.add hr, by simpa using hwt.2.add hl⟩

/-- A point impulse at an integer time. -/
def pulse (k : ℤ) (v : Plane) : Path :=
  ofNormedAddCommGroupDiscrete (fun n => if n = k then v else 0) ‖v‖
    (fun n => by by_cases h : n = k <;> simp [h, norm_nonneg])

@[simp] theorem pulse_at (k : ℤ) (v : Plane) : pulse k v k = v := ite_eq_left rfl

theorem pulse_off (k : ℤ) (v : Plane) {n : ℤ} (hn : n ≠ k) :
    pulse k v n = 0 := ite_eq_right hn

private theorem line_smooth (y : Path) :
    ContDiffAt ℝ ∞ (fun t : ℝ => t • y) 0 :=
  contDiffAt_id.smul contDiffAt_const

private theorem line_deriv (y : Path) :
    HasDerivAt (fun t : ℝ => t • y) y 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).smul_const y

private theorem eval_deriv {g : ℝ → Path} {y : Path} (hg : HasDerivAt g y 0) (k : ℤ) :
    HasDerivAt (fun t => g t k) (y k) 0 :=
  (evalCLM ℝ k : Path →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt 0 hg

private theorem response_smooth {f : Path → Path} (hf : ContDiffAt ℝ ∞ f 0) (y : Path) :
    ContDiffAt ℝ ∞ (fun t : ℝ => f (t • y)) 0 := by
  have hg : ContDiffAt ℝ ∞ f ((0 : ℝ) • y) := by rw [zero_smul ℝ y]; exact hf
  exact hg.comp 0 (line_smooth y)

private theorem response_deriv {f : Path → Path} (hf : ContDiffAt ℝ ∞ f 0) (y : Path) :
    HasDerivAt (fun t : ℝ => f (t • y)) (fderiv ℝ f 0 y) 0 :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv y)
    (zero_smul ℝ y).symm


/-- The derivative at the mark is the forward trace of the linear response.
Subtracting the impulse gives the backward trace. -/
private theorem derivative_traces {A : ℤ → Plane →L[ℝ] Plane}
    {D : Path →L[ℝ] Path} (hd : ∀ y n, D y (n+1) = A n (D y n) + y (n+1))
    (k : ℤ) (v : Plane) :
    Forward (fun n => A n) k (D (pulse k v) k) ∧
    Backward (fun n => A n) k (D (pulse k v) k - v) := by
  have ht := impulse_traces (A := fun n => A n) (y := pulse k v) (k := k)
    (z := D (pulse k v)) (fun _ hn => pulse_off _ _ hn)
    ⟨_, (D (pulse k v)).norm_coe_le_norm⟩ (hd (pulse k v))
  simpa only [pulse_at] using ht


private theorem jump_paths {f : Path → Path} (hf : ContDiffAt ℝ ∞ f 0)
    (h0 : f 0 = x) (he : ∀ᶠ y in 𝓝 (0 : Path), ∀ n : ℤ, f y (n+1) = F n (f y n) + y (n+1))
    (hc : ∀ᶠ z in 𝓝 x, (∀ n : ℤ, n+1 ≠ k → z (n+1) = F n (z n)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖z n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|))
    (v : Plane) :
    ∀ᶠ t in 𝓝 (0 : ℝ), let y := t • pulse k v
      (∀ n : ℤ, f y (n+1) = F n (f y n) + y (n+1)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖f y n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|) := by
  have h1 : Tendsto (fun t : ℝ => t • pulse k v) (𝓝 0) (𝓝 0) := by
    have ht := (line_smooth (pulse k v)).continuousAt.tendsto
    rw [zero_smul ℝ (pulse k v)] at ht
    exact ht
  have h2 : Tendsto f (𝓝 0) (𝓝 x) := by rw [← h0]; exact hf.continuousAt
  filter_upwards [h1.eventually he, (h2.comp h1).eventually hc] with t ht ht'
  refine ⟨ht, ht' ?_⟩
  intro n hn
  dsimp only [Function.comp_apply]
  rw [ht, smul_apply, pulse_off _ _ hn, smul_zero, add_zero]


/-- Vary the jump along the two bounded linear traces. On the incoming
side the uncorrected derivative at the join vanishes. The derivative of
the corrected endpoint is exactly the prescribed backward tangent. -/
theorem crosses_of_response {A : ℤ → Plane →L[ℝ] Plane} {K : ℝ} {f : Path → Path}
    (h : ∀ n, Area (A n)) (hi : HasInverse A (fun _ => 1) K)
    (hx : ∀ n : ℤ, x (n+1) = F n (x n))
    (hf : ContDiffAt ℝ ∞ f 0) (h0 : f 0 = x)
    (he : ∀ᶠ y in 𝓝 (0 : Path), ∀ n : ℤ, f y (n+1) = F n (f y n) + y (n+1))
    (hd : ∀ y n, fderiv ℝ f 0 y (n+1) = A n (fderiv ℝ f 0 y n) + y (n+1))
    (hr : 0 < r)
    (hc : ∀ᶠ z in 𝓝 x, (∀ n : ℤ, n+1 ≠ k → z (n+1) = F n (z n)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖z n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|)) :
    Crosses F x k := by
  have hk : TrivialKernel (fun n => A n) := hi.kernel
  obtain ⟨s, u, hw, hs, hu⟩ := Surjective.splitting hi.onto h k
  have hs' := (hs s).mpr ⟨1, (one_smul ℝ s).symm⟩
  have hu' := (hu u).mpr ⟨1, (one_smul ℝ u).symm⟩
  refine ⟨hx, r, hr, s, u, hw, ?_, ?_⟩
  · let y := pulse k s
    have tr := derivative_traces hd k s
    have ds : fderiv ℝ f 0 y k = s := sub_eq_zero.mp (hk.inter (tr.1.sub hs' h) tr.2)
    refine ⟨fun t => f (t • y), ⟨response_smooth hf y, ?_, ?_⟩, ?_⟩
    · dsimp only
      rw [zero_smul ℝ y, h0]
    · exact ds ▸ eval_deriv (response_deriv hf y) k
    · filter_upwards [jump_paths hf h0 he hc s] with t ht
      obtain ⟨eq, C, hC, hb⟩ := ht
      refine ⟨?_, C, hC, fun n _ => hb n⟩
      intro n hn
      have hne : n + 1 ≠ k := by omega
      simpa only [smul_apply, pulse_off _ _ hne, smul_zero, add_zero] using eq n
  · let y := pulse k (-u)
    have tr := derivative_traces hd k (-u)
    have du : fderiv ℝ f 0 y k = 0 := hk.inter tr.1 (by simpa using tr.2.sub hu' h)
    refine ⟨fun t => f (t • y) - t • y,
      ⟨(response_smooth hf y).sub (line_smooth y), ?_, ?_⟩, ?_⟩
    · dsimp only
      rw [zero_smul ℝ y, h0, sub_zero]
    · have de := eval_deriv ((response_deriv hf y).sub (line_deriv y)) k
      have heq : (fderiv ℝ f 0 y - y) k = u := by
        rw [sub_apply, du, zero_sub]
        simp [y]
      rw [heq] at de
      exact de
    · filter_upwards [jump_paths hf h0 he hc (-u)] with t ht
      obtain ⟨eq, C, hC, hb⟩ := ht
      refine ⟨?_, C, hC, ?_⟩
      · intro n hn
        rw [sub_apply, sub_apply, show f (t • y) (n+1) = _ from eq n, add_sub_cancel_right,
          smul_apply, show y n = 0 from pulse_off _ _ hn.ne, smul_zero, sub_zero]
      · intro n hn
        simpa only [sub_apply, smul_apply, y, pulse_off _ _ hn.ne, smul_zero, sub_zero] using hb n


section FiniteFamily

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {c : ℤ → I} {M : I → E → E} {z : ℤ →ᵇ E}
  {A : ℤ → E →L[ℝ] E} {K : ℝ}

/-- A common derivative bound on the visited portion of the finite family. -/
theorem matrix_bound (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hA : ∀ n, fderiv ℝ (M (c n)) (z n) = A n) :
    ∃ C : ℝ, ∀ n, ‖A n‖ ≤ C := by
  have hc (i : I) := (isCompact_closedBall (0 : E) ‖z‖).exists_bound_of_continuousOn
    ((hM i).continuous_fderiv (by simp)).continuousOn
  choose B hB using hc
  obtain ⟨C, hC⟩ := (Set.finite_range B).bddAbove
  refine ⟨C, fun n => ?_⟩
  rw [← hA n]
  exact (hB (c n) (z n) (by simpa [mem_closedBall] using z.norm_coe_le_norm n)).trans
    (hC (Set.mem_range_self (c n)))


/-- Uniform differentiability, measured at the input to each step. -/
theorem uniform_remainder (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hA : ∀ n, fderiv ℝ (M (c n)) (z n) = A n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 z, ∀ n, ‖M (c n) (y n) - M (c n) (z n) - A n (y n - z n)‖ ≤
      δ * ‖y n - z n‖ := by
  have hu : ∀ᶠ y in 𝓝 z, ∀ i n,
      ‖M i (y n) - M i (z n) - fderiv ℝ (M i) (z n) (y n - z n)‖ ≤
        δ * ‖y n - z n‖ := by
    apply eventually_all.mpr
    intro i
    obtain ⟨ε, hε, he⟩ := Slow.Stable.uniform_radius
      ((hM i).continuous_fderiv (by simp)) ‖z‖ hδ
    filter_upwards [ball_mem_nhds z hε] with y hy
    intro n
    have hn : y n ∈ ball (z n) ε := (dist_coe_le_dist n).trans_lt hy
    exact (convex_ball (z n) ε).norm_image_sub_le_of_norm_fderiv_le'
      (fun w _ => (hM i).differentiable (by simp) w) (he (z n) (z.norm_coe_le_norm n))
      (mem_ball_self hε) hn
  filter_upwards [hu] with y hy
  intro n
  rw [← hA n]
  exact hy (c n) n


/-- All nearby bounded paths which solve the original equation except at
a single join approach the reference orbit exponentially on both tails.
The decay rate can be fixed before selecting the location of the join. -/
theorem jump_decay (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hz : ∀ n, z (n+1) = M (c n) (z n))
    (hA : ∀ n, fderiv ℝ (M (c n)) (z n) = A n)
    (hi : HasInverse A (fun _ => 1) K) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℤ, ∀ᶠ y in 𝓝 z,
      (∀ n : ℤ, n+1 ≠ k → y (n+1) = M (c n) (y n)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖y n - z n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|) := by
  obtain ⟨B, hb⟩ := matrix_bound hM hA
  obtain ⟨T, _, _, ht, _⟩ := hi.equiv hb
  obtain ⟨δ, hδ, ρ, hρ, hdec⟩ := Slow.Persistence.decay_single ht
  refine ⟨ρ, hρ, fun k => ?_⟩
  filter_upwards [uniform_remainder hM hA hδ] with y hy
  intro he
  apply hdec k (y-z)
  intro n hn
  rw [sub_apply, sub_apply, he n hn, hz n]
  exact hy n

end FiniteFamily


section Parameters

universe u v
variable {I : Type v} [Fintype I]

/-- A parameterized finite family is frozen at the chosen parameter when
estimating the jumps. Only derivatives in the phase direction enter. -/
theorem jump_decay_param {P E : Type u}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : I → P × E → E} {p : P} {c : ℤ → I} {z : ℤ →ᵇ E}
    {A : ℤ → E →L[ℝ] E} {K : ℝ}
    (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hz : ∀ n, z (n+1) = M (c n) (p, z n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,z n) (0,v) = A n v)
    (hi : HasInverse A (fun _ => 1) K) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℤ, ∀ᶠ y in 𝓝 z,
      (∀ n : ℤ, n+1 ≠ k → y (n+1) = M (c n) (p, y n)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖y n - z n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|) := by
  let N : I → E → E := fun i y => M i (p, y)
  have hN (i : I) : ContDiff ℝ ∞ (N i) :=
    (hM i).comp (contDiff_const.prodMk contDiff_id)
  apply jump_decay (c := c) hN hz _ hi
  intro n
  have hd := ((hM (c n)).differentiable (by simp) (p,z n)).hasFDerivAt.comp (z n)
    (hasFDerivAt_prodMk_right p (z n))
  have hde : fderiv ℝ (N (c n)) (z n) = _ := hd.fderiv
  rw [hde]
  exact ContinuousLinearMap.ext (hA n)

/-- Local smoothness of the code maps on neighborhoods of their visited
compact sets suffices. Localization is uniform along the bounded orbit. -/
theorem jump_decay_local {P E : Type u}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : I → P × E → E} {p : P} {c : ℤ → I} {z : ℤ →ᵇ E}
    {A : ℤ → E →L[ℝ] E} {K : ℝ} {U : I → Set (P × E)}
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (U i))
    (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, closure ((fun n => (p,z n)) '' {n | c n = i}) ⊆ U i)
    (hz : ∀ n, z (n+1) = M (c n) (p, z n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,z n) (0,v) = A n v)
    (hi : HasInverse A (fun _ => 1) K) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℤ, ∀ᶠ y in 𝓝 z,
      (∀ n : ℤ, n+1 ≠ k → y (n+1) = M (c n) (p, y n)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖y n - z n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|) := by
  obtain ⟨N, hN, he⟩ := Slow.Continuation.localize hM hU hsub
  have hzN : ∀ n, z (n+1) = N (c n) (p,z n) :=
    fun n => (hz n).trans (he.self_of_nhds n).2.self_of_nhds
  have hAN : ∀ n v, fderiv ℝ (N (c n)) (p,z n) (0,v) = A n v := by
    intro n v
    rw [← (he.self_of_nhds n).2.fderiv_eq, hA]
  obtain ⟨ρ, hρ, hc⟩ := jump_decay_param hN hzN hAN hi
  have ht : Tendsto (fun y => (p,y)) (𝓝 z) (𝓝 (p,z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨ρ, hρ, fun k => ?_⟩
  filter_upwards [ht.eventually he, hc k] with y hy hy'
  intro hstep
  exact hy' (fun n hn => (hstep n hn).trans (hy n).2.self_of_nhds)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {M : I → P × Plane → Plane} {p : P} {c : ℤ → I}
  {A : ℤ → Plane →L[ℝ] Plane} {K : ℝ}

/-- Bilateral solvability and preservation of the section area produce
transverse curves through every mark of the orbit. -/
theorem crosses (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (h : ∀ n, Area (A n)) (hi : HasInverse A (fun _ => 1) K) (k : ℤ) :
    Crosses (fun n y => M (c n) (p,y)) x k := by
  obtain ⟨f, hf, h0, he, hd⟩ := Slow.Continuation.forcing hM hx hA hi
  obtain ⟨ρ, hρ, hc⟩ := jump_decay_param hM hx hA hi
  exact crosses_of_response h hi hx hf h0 he hd hρ (hc k)

/-- Transversality on the actual local branches. -/
theorem crosses_local {U : I → Set (P × Plane)}
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (U i))
    (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ U i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (h : ∀ n, Area (A n)) (hi : HasInverse A (fun _ => 1) K) (k : ℤ) :
    Crosses (fun n y => M (c n) (p,y)) x k := by
  obtain ⟨f, hf, h0, he, hd⟩ := Slow.Continuation.forcing_local hM hU hsub hx hA hi
  obtain ⟨ρ, hρ, hc⟩ := jump_decay_local hM hU hsub hx hA hi
  exact crosses_of_response h hi hx hf h0 he hd hρ (hc k)

end Parameters

end Kirchhoff.Transverse
