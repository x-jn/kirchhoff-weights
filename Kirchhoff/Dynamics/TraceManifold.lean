module

public import Kirchhoff.Dynamics.Dichotomy
public import Kirchhoff.Dynamics.Transverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# Local transverse manifolds from a bounded bilateral inverse

At one mark insert a jump parameter. The forward and backward traces
of its derivative are complementary projections. Restricting the parameter
to their ranges produces smooth parametrizations with the identity as
tangent inclusion. A simultaneous inverse function theorem exhibits a
local chart in which the two branches are the coordinate subspaces.
-/

noncomputable section

open Filter Topology Set BoundedContinuousFunction
open scoped ContDiff
open Kirchhoff.Bilateral

namespace Kirchhoff.Dichotomy

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : ℤ → V →L[ℝ] V} {K : ℝ} {x : ℤ →ᵇ V} {k : ℤ}

/-- A prescribed jump at one mark. -/
def spike (k : ℤ) : V →L[ℝ] (ℤ →ᵇ V) :=
  let J : V →ₗ[ℝ] (ℤ →ᵇ V) :=
    { toFun := fun v => ofNormedAddCommGroupDiscrete
        (fun n => if n = k then v else 0) ‖v‖ (fun n => by by_cases h : n = k <;> simp [h])
      map_add' := by
        intro v w
        apply BoundedContinuousFunction.ext
        intro n
        change (if n = k then v + w else 0) =
          (if n = k then v else 0) + (if n = k then w else 0)
        split <;> simp
      map_smul' := by
        intro a v
        apply BoundedContinuousFunction.ext
        intro n
        change (if n = k then a • v else 0) = a • (if n = k then v else 0)
        split <;> simp }
  J.mkContinuous 1 (fun v => by
    rw [one_mul]
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro n
    change ‖if n = k then v else 0‖ ≤ ‖v‖
    split <;> simp)

@[simp] private theorem spike_same (k : ℤ) (v : V) : spike k v k = v := ite_eq_left rfl

private theorem spike_off (k : ℤ) (v : V) {n : ℤ} (hn : n ≠ k) :
    spike k v n = 0 := ite_eq_right hn

theorem spike_norm_le (k : ℤ) (v : V) : ‖spike k v‖ ≤ ‖v‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro n
  by_cases h : n = k
  · subst n
    rw [spike_same]
  · rw [spike_off k v h, norm_zero]
    exact norm_nonneg _

/-- The two traces of a single pulse are the projections along the
opposite trace spaces when the bounded inverse exists. -/
theorem projections {D : (ℤ →ᵇ V) →L[ℝ] (ℤ →ᵇ V)}
    (hd : ∀ y n, D y (n+1) = A n (D y n) + y (n+1)) (k : ℤ) (v : V) :
    D (spike k v) k ∈ forward A k ∧ D (spike k v) k - v ∈ backward A k := by
  let y := spike k v
  constructor
  · refine ⟨D y, ‖D y‖, rfl, (D y).norm_coe_le_norm, fun n hn => ?_⟩
    have hne : n+1 ≠ k := by change k ≤ n at hn; omega
    rw [hd, show y (n+1) = 0 from spike_off k v hne, add_zero]
  · refine ⟨D y - y, ‖D y - y‖, ?_, (D y - y).norm_coe_le_norm, fun n hn => ?_⟩
    · rw [Pi.sub_apply, show y k = v from spike_same k v]
    · rw [Pi.sub_apply, Pi.sub_apply, hd, add_sub_cancel_right,
        show y n = 0 from spike_off k v (ne_of_lt hn), sub_zero]

/-- Smooth germ of bounded paths with the stated trace tangent. -/
structure Marked (x : ℤ →ᵇ V) (k : ℤ) (S : Submodule ℝ V) (g : S → (ℤ →ᵇ V)) : Prop where
  smooth_near : ∀ᶠ a in 𝓝 (0 : S), ContDiffAt ℝ ∞ g a
  base : g 0 = x
  tangent : HasFDerivAt (fun a => g a k) S.subtypeL 0

/-- Smooth traces sharing a transverse local chart and approaching their
reference orbit exponentially in the designated time directions. -/
def TransverseTraces (F : ℤ → V → V) (D : ℤ → Set V) (x : ℤ →ᵇ V) (k : ℤ)
    (S U : Submodule ℝ V) (r : ℝ) : Prop :=
  (∀ n, x (n+1) = F n (x n)) ∧ IsCompl S U ∧ 0 < r ∧
  ∃ (g : S → (ℤ →ᵇ V)) (h : U → (ℤ →ᵇ V)) (e : OpenPartialHomeomorph (S × U) V),
    Marked x k S g ∧ Marked x k U h ∧
    0 ∈ e.source ∧ e 0 = x k ∧ (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ e z) ∧ (∀ᶠ y in 𝓝 (x k), ContDiffAt ℝ ∞ e.symm y) ∧
    (∀ a, e (a,0) = g a k) ∧ (∀ b, e (0,b) = h b k) ∧
    (∀ᶠ a in 𝓝 (0 : S), (∀ n, g a n ∈ D n) ∧ (∀ n ≥ k, g a (n+1) = F n (g a n)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ k, ‖g a n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|)) ∧
    (∀ᶠ b in 𝓝 (0 : U), (∀ n, h b n ∈ D n) ∧ (∀ n < k, h b (n+1) = F n (h b n)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ k, ‖h b n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|))

variable {S U : Submodule ℝ V} {g : S → (ℤ →ᵇ V)} {h : U → (ℤ →ᵇ V)}

/-- Smoothness of the inverse holds on one neighbourhood for all orders. -/
theorem smooth_inverse_near {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace V] (e : OpenPartialHomeomorph V W) {z : V} (hz : z ∈ e.source)
    (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ e y)
    {T : V ≃L[ℝ] W} (hd : HasFDerivAt e T.toContinuousLinearMap z) :
    ∀ᶠ y in 𝓝 (e z), ContDiffAt ℝ ∞ e.symm y := by
  have hi : ∀ᶠ y in 𝓝 z, ∃ L : V ≃L[ℝ] W, L.toContinuousLinearMap = fderiv ℝ e y := by
    have hc : Tendsto (fderiv ℝ e) (𝓝 z) (𝓝 T.toContinuousLinearMap) := by
      rw [← hd.fderiv]
      exact hf.self_of_nhds.continuousAt_fderiv (by simp)
    exact hc.eventually T.nhds
  have ht : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    simpa only [e.left_inv hz] using (e.continuousAt_symm (e.map_source hz)).tendsto
  filter_upwards [e.open_target.mem_nhds (e.map_source hz), ht.eventually hf,
    ht.eventually hi] with y hy hyf hyi
  obtain ⟨L,hL⟩ := hyi
  apply e.contDiffAt_symm (f₀' := L) hy _ hyf
  rw [hL]
  exact (hyf.differentiableAt (by simp)).hasFDerivAt

theorem Marked.smooth (hg : Marked x k S g) : ContDiffAt ℝ ∞ g 0 :=
  hg.smooth_near.self_of_nhds

private theorem Marked.smooth_trace (hg : Marked x k S g) :
    ∀ᶠ z in 𝓝 (0 : S), ContDiffAt ℝ ∞ (fun s => g s k) z :=
  hg.smooth_near.mono fun z hz =>
    (evalCLM ℝ k : (ℤ →ᵇ V) →L[ℝ] V).contDiff.contDiffAt.comp z hz

/-- A single local diffeomorphism straightens both families at the mark. -/
theorem Marked.axes [FiniteDimensional ℝ V] (hc : IsCompl S U)
    (hg : Marked x k S g) (hh : Marked x k U h) :
    ∃ e : OpenPartialHomeomorph (S × U) V, 0 ∈ e.source ∧ e 0 = x k ∧
      (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ e z) ∧ (∀ᶠ y in 𝓝 (x k), ContDiffAt ℝ ∞ e.symm y) ∧
      (∀ a, e (a,0) = g a k) ∧ (∀ b, e (0,b) = h b k) := by
  let : CompleteSpace (S × U) := FiniteDimensional.completeSpace ℝ _
  let H : S × U → V := fun z => g z.1 k + h z.2 k - x k
  let T : (S × U) ≃L[ℝ] V := (S.prodEquivOfIsCompl U hc).toContinuousLinearEquiv
  have H0 : H 0 = x k := by simp [H, hg.base, hh.base]
  have hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ H z := by
    filter_upwards [(continuous_fst.tendsto (0 : S × U)).eventually hg.smooth_trace,
      (continuous_snd.tendsto (0 : S × U)).eventually hh.smooth_trace] with z hz hz'
    exact ((hz.comp z contDiffAt_fst).add (hz'.comp z contDiffAt_snd)).sub contDiffAt_const
  have hH : ContDiffAt ℝ ∞ H 0 := hs.self_of_nhds
  have dH : HasFDerivAt H T.toContinuousLinearMap 0 :=
    (((hg.tangent.comp (0 : S × U) hasFDerivAt_fst).add
      (hh.tangent.comp (0 : S × U) hasFDerivAt_snd)).sub_const (x k))
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hH.toOpenPartialHomeomorph H dH hn, hH.mem_toOpenPartialHomeomorph_source dH hn,
    H0, hs, ?_, ?_, ?_⟩
  · rw [← H0]
    exact smooth_inverse_near (hH.toOpenPartialHomeomorph H dH hn)
      (hH.mem_toOpenPartialHomeomorph_source dH hn) hs dH
  · intro a
    change g a k + h 0 k - x k = g a k
    rw [hh.base, add_sub_cancel_right]
  · intro b
    change g 0 k + h b k - x k = h b k
    rw [hg.base, add_comm, add_sub_cancel_right]

variable {f : (ℤ →ᵇ V) → (ℤ →ᵇ V)}

private theorem forward_marked (hi : HasInverse A (fun _ => 1) K)
    (hf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ f y) (h0 : f 0 = x)
    (hd : ∀ y n, fderiv ℝ f 0 y (n+1) = A n (fderiv ℝ f 0 y n) + y (n+1)) (k : ℤ) :
    Marked x k (forward A k) (fun s => f (spike k (s : V))) := by
  let J : (forward A k) →L[ℝ] (ℤ →ᵇ V) := (spike k).comp (forward A k).subtypeL
  have hfj : ContDiffAt ℝ ∞ f (J 0) := by rw [map_zero]; exact hf.self_of_nhds
  have hj : Tendsto J (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using J.continuous.tendsto 0
  refine ⟨?_, ?_, ?_⟩
  · exact (hj.eventually hf).mono fun a ha => ha.comp a J.contDiff.contDiffAt
  · change f (J 0) = x
    rw [map_zero, h0]
  · have d := (evalCLM ℝ k : (ℤ →ᵇ V) →L[ℝ] V).hasFDerivAt.comp 0
      ((hfj.differentiableAt (by simp)).hasFDerivAt.comp 0 J.hasFDerivAt)
    rw [map_zero] at d
    apply d.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    have hs := projections hd k v.val
    have h := (isCompl_of_inverse hi k).disjoint
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp h _
      ((forward A k).sub_mem hs.1 v.property) hs.2)

private theorem backward_marked (hi : HasInverse A (fun _ => 1) K)
    (hf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ f y) (h0 : f 0 = x)
    (hd : ∀ y n, fderiv ℝ f 0 y (n+1) = A n (fderiv ℝ f 0 y n) + y (n+1)) (k : ℤ) :
    Marked x k (backward A k)
      (fun u => f (spike k (-(u : V))) - spike k (-(u : V))) := by
  let J : (backward A k) →L[ℝ] (ℤ →ᵇ V) := (spike k).comp (-(backward A k).subtypeL)
  have hfj : ContDiffAt ℝ ∞ f (J 0) := by rw [map_zero]; exact hf.self_of_nhds
  have hj : Tendsto J (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using J.continuous.tendsto 0
  refine ⟨?_, ?_, ?_⟩
  · exact (hj.eventually hf).mono fun a ha =>
      (ha.comp a J.contDiff.contDiffAt).sub J.contDiff.contDiffAt
  · change f (J 0) - J 0 = x
    rw [map_zero, h0, sub_zero]
  · have d := (evalCLM ℝ k : (ℤ →ᵇ V) →L[ℝ] V).hasFDerivAt.comp 0
      (((hfj.differentiableAt (by simp)).hasFDerivAt.comp 0 J.hasFDerivAt).sub J.hasFDerivAt)
    rw [map_zero] at d
    apply d.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    have hs := projections hd k (-v.val)
    have h := (isCompl_of_inverse hi k).disjoint
    have van : fderiv ℝ f 0 (spike k (-v.val)) k = 0 :=
      Submodule.disjoint_def.mp h _ hs.1 (by
        simpa using (backward A k).add_mem hs.2 ((backward A k).neg_mem v.property))
    change fderiv ℝ f 0 (spike k (-v.val)) k - spike k (-v.val) k = v.val
    rw [van, spike_same, zero_sub, neg_neg]

variable {F : ℤ → V → V} {r : ℝ}

private theorem nearby (hf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ f y) (h0 : f 0 = x)
    (he : ∀ᶠ y in 𝓝 (0 : ℤ →ᵇ V), ∀ n, f y (n+1) = F n (f y n) + y (n+1))
    (hc : ∀ᶠ z in 𝓝 x, (∀ n : ℤ, n+1 ≠ k → z (n+1) = F n (z n)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖z n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|)) :
    ∀ᶠ v in 𝓝 (0 : V), let y := spike k v
      (∀ n, f y (n+1) = F n (f y n) + y (n+1)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖f y n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|) := by
  have hj : Tendsto (spike k : V →L[ℝ] (ℤ →ᵇ V)) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (spike k : V →L[ℝ] (ℤ →ᵇ V)).continuous.tendsto 0
  have ht : Tendsto f (𝓝 0) (𝓝 x) := by rw [← h0]; exact hf.self_of_nhds.continuousAt
  filter_upwards [hj.eventually he, (ht.comp hj).eventually hc] with v hv hz
  refine ⟨hv,hz ?_⟩
  intro n hn
  dsimp only [Function.comp_apply]
  rw [hv, spike_off k v hn, add_zero]

private theorem Marked.near_domain {D : ℤ → Set V} (hg : Marked x k S g)
    (hD : ∀ᶠ z in 𝓝 x, ∀ n, z n ∈ D n) :
    ∀ᶠ s in 𝓝 (0 : S), ∀ n, g s n ∈ D n := by
  have ht : Tendsto g (𝓝 0) (𝓝 x) := by rw [← hg.base]; exact hg.smooth.continuousAt
  exact ht.eventually hD

/-- Traces supplied by the bounded inverse are tangent spaces of actual
nonlinear branches with exponentially converging iterates. -/
theorem transverse_of_response [FiniteDimensional ℝ V] {D : ℤ → Set V}
    (hx : ∀ n, x (n+1) = F n (x n))
    (hD : ∀ᶠ z in 𝓝 x, ∀ n, z n ∈ D n)
    (hi : HasInverse A (fun _ => 1) K)
    (hf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ f y) (h0 : f 0 = x)
    (he : ∀ᶠ y in 𝓝 (0 : ℤ →ᵇ V), ∀ n, f y (n+1) = F n (f y n) + y (n+1))
    (hd : ∀ y n, fderiv ℝ f 0 y (n+1) = A n (fderiv ℝ f 0 y n) + y (n+1))
    (hr : 0 < r)
    (hc : ∀ᶠ z in 𝓝 x, (∀ n : ℤ, n+1 ≠ k → z (n+1) = F n (z n)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖z n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|)) :
    TransverseTraces F D x k (forward A k) (backward A k) r := by
  have hs := forward_marked hi hf h0 hd k
  have hu := backward_marked hi hf h0 hd k
  have hsu := isCompl_of_inverse hi k
  obtain ⟨e,hsrc,he0,he₁,he₂,hes,heu⟩ := Marked.axes hsu hs hu
  have ds := hs.near_domain hD
  have du := hu.near_domain hD
  refine ⟨hx,hsu,hr,_,_,e,hs,hu,hsrc,he0,he₁,he₂,hes,heu,?_,?_⟩
  · have lim : Tendsto (fun a : forward A k => (a : V)) (𝓝 0) (𝓝 0) :=
      continuous_subtypeVal.tendsto _
    filter_upwards [lim.eventually (nearby hf h0 he hc), ds] with a ha da
    obtain ⟨eq,C,hC,hb⟩ := ha
    refine ⟨da,?_,C,hC,fun n _ => hb n⟩
    intro n hn
    simpa only [spike_off k (a:V) (show n+1 ≠ k by omega), add_zero] using eq n
  · have lim : Tendsto (fun a : backward A k => -(a : V)) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using (show Tendsto (fun a : backward A k => (a : V)) (𝓝 0) (𝓝 0)
        from continuous_subtypeVal.tendsto _).neg
    filter_upwards [lim.eventually (nearby hf h0 he hc), du] with a ha da
    obtain ⟨eq,C,hC,hb⟩ := ha
    let y := spike k (-(a : V))
    let E := ‖(f y - y) k - x k‖
    refine ⟨da,?_,max C E, hC.trans (le_max_left ..),?_⟩
    · intro n hn
      change (f y - y) (n+1) = F n ((f y - y) n)
      rw [sub_apply, sub_apply, show f y (n+1) = _ from eq n, add_sub_cancel_right,
        show y n = 0 from spike_off k _ hn.ne, sub_zero]
    · intro n hn
      change ‖(f y - y) n - x n‖ ≤ _
      rcases hn.eq_or_lt with rfl | hlt
      · simpa only [sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one] using le_max_right C E
      · rw [sub_apply, show y n = 0 from spike_off k _ hlt.ne, sub_zero]
        exact (hb n).trans (mul_le_mul_of_nonneg_right (le_max_left C E) (Real.exp_pos _).le)

variable {I : Type v} [Fintype I] {P : Type u}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ V]
  {M : I → P × V → V} {p : P} {c : ℤ → I} {D : I → Set (P × V)}

open Slow.Continuation Slow.Persistence in
private theorem smooth_response (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (D i))
    (hD : ∀ i, IsOpen (D i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ D i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : HasInverse A (fun _ => 1) K)
    (hf : ContDiffAt ℝ ∞ f 0) (h0 : f 0 = x)
    (he : ∀ᶠ y in 𝓝 0, ∀ n, f y (n+1) = M (c n) (p,f y n) + y (n+1)) :
    ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ f y := by
  obtain ⟨N,hN,hnear⟩ := localize hM hD hsub
  have hA' (n : ℤ) (v : V) : fderiv ℝ (N (c n)) (p,x n) (0,v) = A n v := by
    rw [← (hnear.self_of_nhds n).2.fderiv_eq, hA]
  let H : (ℤ →ᵇ V) → (ℤ →ᵇ V) := fun z => S N hN c (p,z)
  have hH : ContDiff ℝ ∞ H := (contDiff_S N hN c).comp (contDiff_const.prodMk contDiff_id)
  have h0' : H x = 0 := (residual_zero hN c (p,x)).mpr fun n =>
    (hx n).trans (hnear.self_of_nhds n).2.self_of_nhds
  obtain ⟨T,hT⟩ := residual_partial hN hA' hi
  have hd : HasFDerivAt H T.toContinuousLinearMap x := by
    rw [hT]
    exact ((contDiff_S N hN c).differentiable (by simp) (p,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right p x)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hH.contDiffAt.toOpenPartialHomeomorph H hd hn
  have hx' : x ∈ e.source := hH.contDiffAt.mem_toOpenPartialHomeomorph_source hd hn
  have hs : ∀ᶠ y in 𝓝 (e x), ContDiffAt ℝ ∞ e.symm y :=
    smooth_inverse_near e hx' (Eventually.of_forall (fun _ => hH.contDiffAt)) hd
  rw [show e x = 0 from h0'] at hs
  have ht : Tendsto f (𝓝 0) (𝓝 x) := by rw [← h0]; exact hf.continuousAt
  have eq : f =ᶠ[𝓝 0] e.symm := by
    filter_upwards [he, ht.eventually (e.open_source.mem_nhds hx'),
      (tendsto_const_nhds.prodMk_nhds ht).eventually hnear] with y hy hsrc hy'
    have ey : e (f y) = y := by
      apply (residual_iff hN c (p,f y) y).mpr
      intro n
      rw [hy, (hy' n).2.self_of_nhds]
    exact (e.left_inv hsrc).symm.trans (congrArg e.symm ey)
  filter_upwards [eq.eventuallyEq_nhds,hs] with y hy hs'
  exact hs'.congr_of_eventuallyEq hy

/-- A decay estimate obtained in a fixed neighbourhood may be used
without shrinking its rate separately at each orbit. -/
theorem transverse_local_of_decay (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (D i))
    (hD : ∀ i, IsOpen (D i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ D i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : HasInverse A (fun _ => 1) K)
    (hr : 0 < r)
    (hc : ∀ k : ℤ, ∀ᶠ y in 𝓝 x,
      (∀ n, n+1 ≠ k → y (n+1) = M (c n) (p,y n)) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖y n - x n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|)) :
    ∀ k, TransverseTraces (fun n y => M (c n) (p,y))
      (fun n => {y | (p,y) ∈ D (c n)}) x k (forward A k) (backward A k) r := by
  obtain ⟨g,hg,h0,he,hd⟩ := Slow.Continuation.forcing_local hM hD hsub hx hA hi
  obtain ⟨_,_,hnear⟩ := Slow.Continuation.localize hM hD hsub
  have ht : Tendsto (fun y => (p,y)) (𝓝 x) (𝓝 (p,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have dom : ∀ᶠ y in 𝓝 x, ∀ n, y n ∈ {q | (p,q) ∈ D (c n)} :=
    (ht.eventually hnear).mono (fun _ hy n => (hy n).1)
  have hs := smooth_response hM hD hsub hx hA hi hg h0 he
  exact fun j => transverse_of_response hx dom hi hs h0 he hd hr (hc j)

/-- The nonlinear transversality theorem for finitely many local section
maps and an arbitrary prescribed bilateral itinerary. -/
theorem transverse_local (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (D i))
    (hD : ∀ i, IsOpen (D i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ D i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : HasInverse A (fun _ => 1) K) :
    ∃ r > (0 : ℝ), ∀ k, TransverseTraces (fun n y => M (c n) (p,y))
      (fun n => {y | (p,y) ∈ D (c n)}) x k (forward A k) (backward A k) r := by
  obtain ⟨ρ,hρ,hc⟩ := Transverse.jump_decay_local hM hD hsub hx hA hi
  exact ⟨ρ,hρ,transverse_local_of_decay hM hD hsub hx hA hi hρ hc⟩

end Kirchhoff.Dichotomy
