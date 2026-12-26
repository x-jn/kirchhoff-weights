module

public import Weights.BoundaryRegular
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Differentiating smooth L² families through their representatives

One convergent subsequence suffices. This permits exceptional sets depending
on the parameter and avoids a pointwise integrable majorant for derivatives.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {d : ℕ} {U : Set (Space d)} {J : Set ℝ} {t : ℝ}

/-- Agreement of the strong L² derivative with any a.e. pointwise derivative,
including at endpoints of the time interval. -/
theorem ae_eq_of_hasDerivWithinAt_L2
    {f : ℝ → Space d → ℝ} {g : Space d → ℝ} {F : ℝ → H U} {G : H U}
    (ht : t ∈ J) (hu : UniqueDiffWithinAt ℝ J t)
    (he : ∀ s ∈ J, f s =ᵐ[μ U] F s)
    (hF : HasDerivWithinAt F G J t)
    (hf : ∀ᵐ x ∂μ U, HasDerivWithinAt (fun s => f s x) (g x) J t) :
    g =ᵐ[μ U] G := by
  have : (𝓝[J \ {t}] t).NeBot :=
    accPt_principal_iff_nhdsWithin.mp hu.accPt
  obtain ⟨r, hr, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hasDerivWithinAt_iff_tendsto_slope.mp hF)).exists_seq_tendsto_ae'
  have hs : ∀ᵐ x ∂μ U, ∀ n, r n ∈ J →
      slope F t (r n) x = slope (fun s => f s x) t (r n) := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases h : r n ∈ J
    · simp only [slope_def_module]
      filter_upwards [he t ht, he (r n) h,
        Lp.coeFn_smul (r n - t)⁻¹ (F (r n) - F t),
        Lp.coeFn_sub (F (r n)) (F t)] with x hx hy ha hb
      intro _
      simp only [ha, Pi.smul_apply, hb, Pi.sub_apply, hx, hy]
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hs, hf, hlim] with x hx hd hl
  refine tendsto_nhds_unique ((hasDerivWithinAt_iff_tendsto_slope.mp hd).comp hr) ?_
  refine hl.congr' ?_
  filter_upwards [hr.eventually self_mem_nhdsWithin] with n hn
  exact hx n hn.1

namespace L2Plot

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {S : Set E} {T : Set B}
  {f g : E → Space d → ℝ}

theorem congr (hf : L2Plot U S f) (he : ∀ p ∈ S, f p =ᵐ[μ U] g p) :
    L2Plot U S g := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨F, hF, fun p hp => (he p hp).symm.trans (h p hp)⟩

theorem congrOn (hf : L2Plot U S f) (ho : IsOpen U)
    (he : ∀ p ∈ S, EqOn (f p) (g p) U) : L2Plot U S g := by
  apply hf.congr
  intro p hp
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using he p hp hx

theorem comp (hf : L2Plot U S f) {a : B → E}
    (ha : ContDiffOn ℝ ∞ a T) (hm : MapsTo a T S) :
    L2Plot U T (fun p => f (a p)) := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨F ∘ a, hF.comp ha hm, fun _ hp => h _ (hm hp)⟩

theorem add (hf : L2Plot U S f) (hg : L2Plot U S g) :
    L2Plot U S (fun p x => f p x + g p x) := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨G, hG, h'⟩ := hg
  exact ⟨_, hF.add hG, fun p hp =>
    ((h p hp).add (h' p hp)).trans (Lp.coeFn_add _ _).symm⟩

theorem sub (hf : L2Plot U S f) (hg : L2Plot U S g) :
    L2Plot U S (fun p x => f p x - g p x) := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨G, hG, h'⟩ := hg
  exact ⟨_, hF.sub hG, fun p hp =>
    ((h p hp).sub (h' p hp)).trans (Lp.coeFn_sub _ _).symm⟩

theorem neg (hf : L2Plot U S f) : L2Plot U S (fun p x => -f p x) := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨_, hF.neg, fun p hp => (h p hp).neg.trans (Lp.coeFn_neg _).symm⟩

theorem sum {ι : Type*} [Fintype ι] {a : ι → E → Space d → ℝ}
    (ha : ∀ i, L2Plot U S (a i)) :
    L2Plot U S (fun p x => ∑ i, a i p x) := by
  unfold L2Plot at ha
  choose A hA h using ha
  refine ⟨fun p => ∑ i, A i p, ContDiffOn.sum (fun i _ => hA i), fun p hp => ?_⟩
  refine EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum _ (fun i => A i p)).symm
  filter_upwards [ae_all_iff.mpr (fun i => h i p hp)] with x hx
  exact Finset.sum_congr rfl (fun i _ => hx i)

theorem derivWithin {f g : ℝ → Space d → ℝ}
    (hf : L2Plot U J f) (hu : UniqueDiffOn ℝ J)
    (hd : ∀ t ∈ J, ∀ᵐ x ∂μ U, HasDerivWithinAt (fun r => f r x) (g t x) J t) :
    L2Plot U J g := by
  obtain ⟨F, hF, he⟩ := hf
  refine ⟨_root_.derivWithin F J, hF.derivWithin (m := ∞) hu (by simp), fun t ht => ?_⟩
  exact ae_eq_of_hasDerivWithinAt_L2 ht (hu t ht) he
    ((hF.differentiableOn (by simp)) t ht).hasDerivWithinAt (hd t ht)

/-- A parameter direction remaining in the parameter set for small displacements.
There is no requirement that the other directions be interior. -/
theorem direction (hf : L2Plot U S f) (hu : UniqueDiffOn ℝ S) (v : E)
    (hm : ∀ p ∈ S, ∀ᶠ r : ℝ in 𝓝 0, p + r • v ∈ S)
    (hd : ∀ p ∈ S, ∀ᵐ x ∂μ U, HasDerivAt (fun r : ℝ => f (p + r • v) x) (g p x) 0) :
    L2Plot U S g := by
  obtain ⟨F, hF, he⟩ := hf
  refine ⟨fun p => fderivWithin ℝ F S p v,
    (hF.fderivWithin hu (by simp)).clm_apply contDiffOn_const, fun p hp => ?_⟩
  let a : ℝ → E := fun r => p + r • v
  have h0 : p = a 0 := by simp [a]
  have ha : HasDerivAt a v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hA : HasDerivAt (F ∘ a) (fderivWithin ℝ F S p v) 0 :=
    ((hF.differentiableOn (by simp)) p hp).hasFDerivWithinAt.comp_hasDerivAt_of_eq
      0 ha (hm p hp) h0
  have hT : a ⁻¹' S ∈ 𝓝 (0 : ℝ) := hm p hp
  refine ae_eq_of_hasDerivWithinAt_L2 (f := f ∘ a) (mem_of_mem_nhds hT)
    (uniqueDiffWithinAt_of_mem_nhds hT) (fun _ hr => he _ hr)
    hA.hasDerivWithinAt ?_
  filter_upwards [hd p hp] with x hx using hx.hasDerivWithinAt

end L2Plot

end Kirchhoff.Weights.Domains
