module

public import Damping.TerminalMotion

@[expose] public section

/-!
# Uniform passage through all polynomially weighted modal sums

On any compact preterminal interval the finite paths converge in weighted
absolute sums, even before rescaling. The strain and the doubled nonlinear
energy converge uniformly there. Adapted from the compact-interval method
of Jianuo Xu, Kirchhoff/Analysis/Limit.lean,
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743 (CC BY 4.0).
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Set Filter
open Kirchhoff.Analysis.Limit
open scoped Topology

/-- Uniform convergence in every polynomially weighted absolute sum.
The proof also records summability for all sufficiently late truncations. -/
theorem moment_uniform {T τ : ℝ} {Y : ℕ → ℝ → ℕ → ℝ} {y : ℝ → ℕ → ℝ}
    (hY : Majorant T Y) (hy : Converges T Y y)
    (hc : ∀ N n, Continuous (fun t => Y N t n)) (hτ : τ ∈ Ico 0 T) (k : ℕ) :
    (∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ,
      Summable (fun n => freq n ^ k * |Y N t n - y t n|)) ∧
    TendstoUniformlyOn (fun N t => ∑' n, freq n ^ k * |Y N t n - y t n|)
      (fun _ => 0) atTop (Icc 0 τ) := by
  obtain ⟨M,hM,hm⟩ := hY τ hτ k
  have hc' (n : ℕ) : ContinuousOn (fun t => y t n) (Icc 0 τ) :=
    (hy τ hτ n).continuousOn (Eventually.of_forall (fun N => (hc N n).continuousOn)).frequently
  let A (N n : ℕ) : C(Icc (0:ℝ) τ, ℝ) :=
    ⟨fun t => freq n ^ k * Y N t n,(continuous_const.mul (hc N n)).comp continuous_subtypeVal⟩
  let a (n : ℕ) : C(Icc (0:ℝ) τ, ℝ) :=
    ⟨fun t => freq n ^ k * y t n,continuous_const.mul (hc' n).domRestrict⟩
  have ha (n : ℕ) : Tendsto (fun N => A N n) atTop (𝓝 (a n)) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp
        ((@Real.uniformContinuous_const_mul (freq n ^ k)).comp_tendstoUniformlyOn (hy τ hτ n)))
  have hA : ∀ᶠ N in atTop, ∀ n, ‖A N n‖ ≤ M n := by
    filter_upwards [hm] with N hN n
    have hf : 0 ≤ freq n ^ k := by unfold freq; positivity
    have h0 := (mul_nonneg hf (abs_nonneg _)).trans (hN 0 ⟨le_rfl,hτ.1⟩ n)
    apply (ContinuousMap.norm_le _ h0).mpr
    intro t
    change ‖freq n ^ k * Y N t n‖ ≤ M n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hf]
    exact hN t t.2 n
  have hdiff : ∀ᶠ N in atTop, ∀ n, ‖‖A N n - a n‖‖ ≤ M n + M n := by
    filter_upwards [hA] with N hn n
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hn n)
      (le_of_tendsto (ha n).norm (hA.mono fun _ h => h n)))
  have ht : Tendsto (fun N => ∑' n, ‖A N n - a n‖) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := fun N n => ‖A N n - a n‖) (g := fun _ => 0) (hM.add hM)
      (fun n => by simpa using ((ha n).sub_const (a n)).norm) hdiff
  have hs : ∀ᶠ N in atTop, Summable (fun n => ‖A N n - a n‖) :=
    hdiff.mono fun _ h => Summable.of_norm_bounded (hM.add hM) h
  have hle (N : ℕ) {t : ℝ} (ht : t ∈ Icc 0 τ) (n : ℕ) :
      freq n ^ k * |Y N t n - y t n| ≤ ‖A N n - a n‖ := by
    apply le_trans _ (ContinuousMap.norm_coe_le_norm (A N n - a n) ⟨t,ht⟩)
    change _ ≤ ‖freq n ^ k * Y N t n - freq n ^ k * y t n‖
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by unfold freq; positivity : 0 ≤ freq n ^ k)]
  have hs' : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ,
      Summable (fun n => freq n ^ k * |Y N t n - y t n|) :=
    hs.mono fun N h _ ht => Summable.of_nonneg_of_le
      (fun n => by unfold freq; positivity) (hle N ht) h
  refine ⟨hs',Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hs,hs',ht.eventually (gt_mem_nhds hε)] with N hN hN' hεN t ht
  rw [dist_zero_left,Real.norm_of_nonneg (tsum_nonneg (fun _ => by unfold freq; positivity))]
  exact ((hN' t ht).tsum_le_tsum (hle N ht) hN).trans_lt hεN

namespace Approximation.Trajectory

variable {β E τ : ℝ} {γ : ℝ → ℝ} {P : Approximation β E γ} (S : P.Trajectory)

theorem continuous_X (N n : ℕ) : Continuous (fun t => (P.Xc ∘ S.φ) N t n) :=
  ((P.lipschitz_X n).choose_spec (S.φ N)).continuous

theorem continuous_V (N n : ℕ) : Continuous (fun t => (P.Vc ∘ S.φ) N t n) :=
  ((P.lipschitz_V n).choose_spec (S.φ N)).continuous

theorem weighted_uniform (hτ : τ ∈ Ico 0 S.T) (k : ℕ) :
    TendstoUniformlyOn (fun N t => ∑' n, freq n ^ k * |P.X (S.φ N) t n - S.x t n|)
      (fun _ => 0) atTop (Icc 0 τ) ∧
    TendstoUniformlyOn (fun N t => ∑' n, freq n ^ k * |P.V (S.φ N) t n - S.v t n|)
      (fun _ => 0) atTop (Icc 0 τ) := by
  constructor
  · apply (moment_uniform S.majorX S.convX S.continuous_X hτ k).2.congr
    filter_upwards [S.before hτ] with N hN t ht
    simp only [Function.comp_apply,P.Xc_eq (hN ht)]
  · apply (moment_uniform S.majorV S.convV S.continuous_V hτ k).2.congr
    filter_upwards [S.before hτ] with N hN t ht
    simp only [Function.comp_apply,P.Vc_eq (hN ht)]

theorem strains_uniform (hτ : τ ∈ Ico 0 S.T) :
    TendstoUniformlyOn (fun N => modalStrain (P.X (S.φ N))) (modalStrain S.x)
      atTop (Icc 0 τ) ∧
    TendstoUniformlyOn (fun N => modalStrain (P.V (S.φ N))) (modalStrain S.v)
      atTop (Icc 0 τ) := by
  constructor
  · apply (strain_uniform S.convX S.majorX S.continuous_X hτ).congr
    filter_upwards [S.before hτ] with N hN t ht
    simp only [modalStrain,Function.comp_apply,P.Xc_eq (hN ht)]
  · apply (strain_uniform S.convV S.majorV S.continuous_V hτ).congr
    filter_upwards [S.before hτ] with N hN t ht
    simp only [modalStrain,Function.comp_apply,P.Vc_eq (hN ht)]

theorem energy_uniform (hτ : τ ∈ Ico 0 S.T) :
    TendstoUniformlyOn (fun N => modalEnergy β (P.X (S.φ N)) (P.V (S.φ N)))
      (modalEnergy β S.x S.v) atTop (Icc 0 τ) := by
  have h := law_tendsto (m := fun z : ℝ => β * z + z^2 / 2)
    (fun _ _ => by fun_prop) S.majorX S.convX S.continuous_X τ hτ
  have hv := strain_uniform S.convV S.majorV S.continuous_V hτ
  have he : TendstoUniformlyOn (fun N => modalEnergy β (P.Xc (S.φ N)) (P.Vc (S.φ N)))
      (modalEnergy β S.x S.v) atTop (Icc 0 τ) := by
    unfold modalEnergy
    simp only [add_assoc]
    exact hv.add h
  apply he.congr
  filter_upwards [S.before hτ] with N hN t ht
  exact energy_clamped (hN ht)

end Approximation.Trajectory
end Damping.Terminal
