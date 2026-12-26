module

public import Kirchhoff.Cascade.CutPersistence
public import Kirchhoff.Cascade.CutProfile

@[expose] public section

/-!
# Continuing a physical connection in the full parameter vector

Both scalar parameters of the equation and every frequency vary.
The implicit function is taken in the space of bounded sequences.
The tail comparison uses the prescribed two families of fixed points.

The uniform tail argument below is adapted from Jianuo Xu,
x-jn/kirchhoff-gevrey at ce2beb3e420baa4b9fc26f1520cacfe27ef0c743,
Kirchhoff/Cascade/CutPersistence.lean. Here the parameter space is
the entire base of a marked section.
-/

noncomputable section

open Set Filter BoundedContinuousFunction
open scoped Topology ContDiff

namespace Kirchhoff.Weights.Inverse

open Modal Modal.Mark Slow.Continuation Cascade Cascade.Cut Cascade.UniformInverse

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}
    {p : Base ι} {x : ℤ →ᵇ Coords r}

theorem nominal_of_continued {ν C K : ℝ} {l u : Coords r}
    (hc : b.Continued ν C K p x l u) (hν : 0 < ν) :
    b.Nominal p x l u := by
  have ht {s : Filter ℤ} (hd : Tendsto Profile.distance s atTop) {v : Coords r}
      (hv : ∀ᶠ i in s, ‖x i-v‖ ≤ C * Real.exp (-ν * Profile.distance i)) :
      Tendsto x s (𝓝 v) := by
    have he : Tendsto (fun i => Real.exp (-ν * Profile.distance i)) s (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hd.const_mul_atTop_of_neg (neg_neg_of_pos hν))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hv
      (by simpa using he.const_mul C)
  exact ⟨hc.toOrbit,hc.first,hc.last,
    ht Profile.distance_left ((eventually_le_atBot (0:ℤ)).mono
      fun _ hi => hc.geometric.left_profile_bound le_rfl hi),
    ht Profile.distance_right ((eventually_gt_atTop (0:ℤ)).mono
      fun _ hi => hc.geometric.right_profile_bound le_rfl hi),K,hc.inverse⟩

private theorem constant_path {l : Base ι → Coords r} (hl : ContinuousAt l p) :
    ContinuousAt (fun q => BoundedContinuousFunction.const ℤ (l q)) p := by
  have hi : Isometry (BoundedContinuousFunction.const ℤ (β := Coords r)) := by
    apply Isometry.of_dist_eq
    intro y z
    rw [dist_eq_norm,dist_eq_norm]
    exact norm_const_eq (α := ℤ) (y-z)
  exact hi.continuous.continuousAt.comp hl

open Real in

private theorem tail_bound {t k x D C μ r : ℝ} (hμ : 0 < μ) (hr : μ ≤ r) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : x ≤ D) (h : k ≤ t → x ≤ C * exp (-r * (t-k))) :
    x ≤ (D+C) * exp (μ*k) * exp (-μ*t) := by
  rw [mul_assoc, ← exp_add]
  rcases le_total k t with hk | hk
  · refine (h hk).trans (mul_le_mul (by linarith) (exp_le_exp.mpr ?_)
      (exp_pos _).le (by linarith))
    nlinarith
  · refine hx.trans ((le_add_of_nonneg_right hC).trans ?_)
    exact le_mul_of_one_le_right (add_nonneg hD hC) (Real.one_le_exp (by nlinarith))

variable {l u : Base ι → Coords r} {f : Base ι → (ℤ →ᵇ Coords r)}

open Real in
private theorem extend_tails {i j : ℤ} {a d C A : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hf : ContinuousAt f p) (hl : ContinuousAt l p) (hu : ContinuousAt u p)
    (hi : ∀ᶠ q in 𝓝 p, ∀ n : ℤ, n ≤ i →
      ‖f q n - l q‖ ≤ C * exp (-a * ((i:ℝ)-n)))
    (hj : ∀ᶠ q in 𝓝 p, ∀ n : ℤ, j ≤ n →
      ‖f q n - u q‖ ≤ A * exp (-d * ((n:ℝ)-j))) :
    ∃ μ M : ℝ, 0 < μ ∧ 0 ≤ M ∧ ∀ᶠ q in 𝓝 p, Geometric μ M (f q) (l q) (u q) := by
  let μ := min a d
  have hμ : 0 < μ := lt_min ha hd
  let D := ‖f p‖ + ‖l p‖ + ‖u p‖ + 1
  have hD : 0 ≤ D := by unfold D; positivity
  let L := (D+C) * exp (μ * -(i:ℝ))
  let R := (D+A) * exp (μ * ((j:ℝ)-1))
  have hL : 0 ≤ L := by unfold L; positivity
  have hb : ∀ᶠ q in 𝓝 p, ‖f q‖ + ‖l q‖ + ‖u q‖ < D :=
    ((hf.norm.add hl.norm).add hu.norm).eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨μ,max L R,hμ,hL.trans (le_max_left _ _),?_⟩
  filter_upwards [hb,hi,hj] with q hq hqL hqR
  constructor
  · intro n
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    apply tail_bound hμ (min_le_left _ _) hC hD
    · refine (norm_sub_le _ _).trans ?_
      linarith [(f q).norm_coe_le_norm (-(n:ℤ)),norm_nonneg (u q)]
    · intro hn
      have ht : -(n:ℝ) ≤ i := by linarith
      have h₀ := hqL (-(n:ℤ)) (by exact_mod_cast ht)
      push_cast at h₀
      rwa [show (n:ℝ) - -i = (i:ℝ) - -n by ring]
  · intro n
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    apply tail_bound hμ (min_le_right _ _) hA hD
    · refine (norm_sub_le _ _).trans ?_
      linarith [(f q).norm_coe_le_norm ((n:ℤ)+1),norm_nonneg (l q)]
    · intro hn
      have ht : (j:ℝ) ≤ n+1 := by linarith
      have h₀ := hqR ((n:ℤ)+1) (by exact_mod_cast ht)
      push_cast at h₀
      rwa [show (n:ℝ) - (j-1) = n+1 - (j:ℝ) by ring]


theorem continue_parameters (hn : b.Nominal p x (l p) (u p))
    (hl : ContinuousAt l p) (hu : ContinuousAt u p)
    (hlf : ∀ᶠ q in 𝓝 p, b.Fixed 0 q (l q))
    (huf : ∀ᶠ q in 𝓝 p, b.Fixed 2 q (u q)) :
    ∃ (f : Base ι → ℤ →ᵇ Coords r) (μ C K : ℝ), 0 < μ ∧ 0 ≤ C ∧ 0 < K ∧
      f p = x ∧ ContDiffAt ℝ ∞ f p ∧
      (∀ᶠ q in 𝓝 p, b.Continued μ C K q (f q) (l q) (u q)) ∧
      ∀ᶠ w : Base ι × (ℤ →ᵇ Coords r) in 𝓝 (p,x),
        b.Orbit w.1 w.2 → f w.1 = w.2 := by
  obtain ⟨_,hI⟩ := hn.inverse
  obtain ⟨f,K,hK,hf,h0,hO,huni⟩ :=
    continue_inverse b.smooth_on b.open_source hn.inside hn.step (fun _ _ => rfl) hI
  obtain ⟨G,hG,he,heL,heU⟩ := hn.local_maps
  have ht : Tendsto (fun q => (q,f q)) (𝓝 p) (𝓝 (p,x)) := by
    rw [← h0]
    exact tendsto_id.prodMk_nhds hf.continuousAt
  have hfR : ∀ᶠ q in 𝓝 p, ∀ n, f q (n+1) = G (tag n) (q,f q n) := by
    filter_upwards [hO,ht.eventually he] with q hq hq' n
    exact (hq.1 n).trans (hq' n).self_of_nhds
  have hA (n : ℤ) (v : Coords r) :
      fderiv ℝ (G (tag n)) (p,f p n) (0,v) = b.matrix p x n v := by
    rw [h0,matrices_apply,(he.self_of_nhds n).fderiv_eq]
  have hlR : ∀ᶠ q in 𝓝 p, ∀ _ : ℤ, l q = G 0 (q,l q) := by
    filter_upwards [hlf,(tendsto_id.prodMk_nhds hl).eventually heL] with q hq hq' _
    exact hq.eq.trans hq'
  have huR : ∀ᶠ q in 𝓝 p, ∀ _ : ℤ, u q = G 2 (q,u q) := by
    filter_upwards [huf,(tendsto_id.prodMk_nhds hu).eventually heU] with q hq hq' _
    exact hq.eq.trans hq'
  have hL := Slow.Persistence.left_decay (d := fun _ => 0) hG hf.continuousAt
    (constant_path hl) hfR hlR hA hI
    ((eventually_lt_atBot (0:ℤ)).mono (fun _ hi => tag_left hi))
    (by simpa only [h0,sub_self,BoundedContinuousFunction.const_apply'] using
      hn.past.sub (tendsto_const_nhds (x := l p)))
  have hR := Slow.Persistence.right_decay (d := fun _ => 2) hG hf.continuousAt
    (constant_path hu) hfR huR hA hI
    ((eventually_gt_atTop (0:ℤ)).mono (fun _ hi => tag_right hi))
    (by simpa only [h0,sub_self,BoundedContinuousFunction.const_apply'] using
      hn.future.sub (tendsto_const_nhds (x := u p)))
  obtain ⟨i,a,ha,C,hC,hi⟩ := hL
  obtain ⟨j,d,hd,A,hB,hj⟩ := hR
  obtain ⟨μ,D,hμ,hD,hg⟩ := extend_tails ha hd hC hB hf.continuousAt hl hu hi hj
  refine ⟨f,μ,D,K,hμ,hD,hK,h0,hf,?_,huni.mono fun w hw how => hw.mp how.step⟩
  filter_upwards [hO,hg,hlf,huf] with q hq hgeom hfirst hlast
  exact ⟨⟨fun n => hq.2.1 (tag n) (subset_closure ⟨n,rfl,rfl⟩),hq.1⟩,
    hfirst,hlast,hgeom,hq.2.2,hq.2.1⟩


/-- The restriction to the fixed physical energy coincides with any
previously selected continuous frequency continuation. -/
theorem continue_base (hn : b.Nominal p x (l p) (u p))
    (hl : ContinuousAt l p) (hu : ContinuousAt u p)
    (hlf : ∀ᶠ q in 𝓝 p, b.Fixed 0 q (l q))
    (huf : ∀ᶠ q in 𝓝 p, b.Fixed 2 q (u q)) :
    ∃ (f : Base ι → ℤ →ᵇ Coords r) (μ C : ℝ), 0 < μ ∧ 0 ≤ C ∧
      f p = x ∧ ContDiffAt ℝ ∞ f p ∧
      (∀ᶠ q in 𝓝 p, b.Orbit q (f q) ∧ Geometric μ C (f q) (l q) (u q)) ∧
      ∀ g : (ι → ℝ) → ℤ →ᵇ Coords r, ContinuousAt g p.2 → g p.2 = x →
        (∀ᶠ h in 𝓝 p.2, b.Orbit (p.1,h) (g h)) →
        ∀ᶠ h in 𝓝 p.2, f (p.1,h) = g h := by
  obtain ⟨f,μ,C,_,hμ,hC,_,h0,hf,he,huni⟩ := continue_parameters hn hl hu hlf huf
  refine ⟨f,μ,C,hμ,hC,h0,hf,he.mono fun _ h => ⟨h.toOrbit,h.geometric⟩,?_⟩
  intro g hg hx hg'
  have ht : Tendsto (fun h => ((p.1,h),g h)) (𝓝 p.2) (𝓝 (p,x)) := by
    rw [← hx]
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds hg
  filter_upwards [ht.eventually huni,hg'] with h hu ho
  exact hu ho

end Kirchhoff.Weights.Inverse
