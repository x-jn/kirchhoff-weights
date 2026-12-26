module

public import Weights.Global
public import Weights.GlobalLimitUniqueness
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Uniqueness and conservation for strong string evolutions

The strong norms imply differentiability of the physical stiffness by
polarization. This recovers the local modal majorant for arbitrary strong
solutions, so the inverse-frequency comparison applies to all of them.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory GlobalModes
open scoped Topology lp RealInnerProductSpace

namespace StrongEvolution

variable {u v : ℝ → ℝ → ℝ}

def posModes (u : ℝ → ℝ → ℝ) (t : ℝ) (n : ℕ) := freq n * coeff (u t) n

def velModes (v : ℝ → ℝ → ℝ) (t : ℝ) (n : ℕ) := coeff (v t) n

theorem firstMoment (hs : StrongEvolution u v) (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun n => freq n * (posModes u t n ^ 2 + velModes v t n ^ 2)) := by
  obtain ⟨X,V,Q,P,hX,hV,_⟩ := hs
  have hm (z : ℓ²(ℕ, ℝ)) : Summable (fun n => z n ^ 2) := by
    simpa only [Real.inner_apply, ← sq] using lp.summable_inner (𝕜 := ℝ) z z
  apply ((hm (X t)).add (hm (V t))).congr
  intro n
  simp only [hX t ht n, hV t ht n, posModes, velModes, mul_pow,
    Real.sq_sqrt (freq_pos n).le,mul_add]

/-- The derivative uses the lower-order displacement curve and the
higher-order velocity. No derivative of the higher-order displacement is used. -/
theorem stiffness_regular (hs : StrongEvolution u v) :
    ContinuousOn (stiffness (posModes u)) (Ici 0) ∧
    ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ ∀ t : ℝ, 0 < t →
      HasDerivAt (stiffness (posModes u)) (g t) t := by
  obtain ⟨X,V,Q,P,hX,hV,hQ,hP,cX,cV,cQ,cP,dQ,dP⟩ := hs
  have pair (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
      ⟪Q t, X s⟫ = ∑' n, posModes u t n * posModes u s n := by
    rw [lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    rw [Real.inner_apply, hX s hs n, hQ t ht n]
    simp only [posModes]
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (freq_pos n)).ne']
  have same (t : ℝ) (ht : 0 ≤ t) : stiffness (posModes u) t = 1 + ⟪Q t, X t⟫ := by
    rw [pair t t ht ht]
    simp only [stiffness,modalStrain,sq]
  have symm (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) : ⟪Q t, X s⟫ = ⟪Q s, X t⟫ := by
    rw [pair t s ht hs,pair s t hs ht]
    exact tsum_congr fun _ => mul_comm _ _
  refine ⟨(continuousOn_const (c := (1:ℝ)) |>.add (cQ.inner (𝕜 := ℝ) cX)).congr same,
    fun t => ⟪V t, X t + X t⟫, cV.inner (𝕜 := ℝ) (cX.add cX), ?_⟩
  intro t ht
  have hq := hasDerivAt_iff_tendsto_slope.mp ((dQ t ht.le).hasDerivAt (Ici_mem_nhds ht))
  have hx : Tendsto X (𝓝[≠] t) (𝓝 (X t)) :=
    (cX.continuousAt (Ici_mem_nhds ht)).continuousWithinAt
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hq.inner (𝕜 := ℝ) (hx.add_const (X t))).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht)] with s hst
  change ⟪slope Q t s, X s + X t⟫ = slope (stiffness (posModes u)) t s
  rw [slope_def_module, slope_def_module, real_inner_smul_left, smul_eq_mul,
    inner_sub_left, inner_add_right, inner_add_right, symm s t hst ht.le,
    same s hst, same t ht.le]
  ring

/-- Recover the a priori bound from an arbitrary strong evolution. -/
theorem toGlobalModes (hs : StrongEvolution u v) (he : StringEvolution u v) :
    GlobalModes (posModes u 0) (velModes v 0) (posModes u) (velModes v) := by
  let x := posModes u
  let z := velModes v
  have dx (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      HasDerivWithinAt (fun s => x s n) (freq n * z t n) (Ici 0) t :=
    ((he t ht).2.2.2.2.2.2 n).1.const_mul (freq n)
  have dz (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      HasDerivWithinAt (fun s => z s n) (-freq n * stiffness x t * x t n) (Ici 0) t := by
    apply ((he t ht).2.2.2.2.2.2 n).2.congr_deriv
    unfold x stiffness modalStrain posModes
    ring
  refine ⟨fun _ => ⟨rfl,rfl⟩,?_,fun t ht => (he t ht).2.2.2.2.2.1,dx,dz⟩
  intro T hT
  obtain ⟨hc,g,hg,dg⟩ := hs.stiffness_regular
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mono
    (show Icc 0 T ⊆ Ici (0:ℝ) from Icc_subset_Ici_self))
  have hK0 := (norm_nonneg _).trans (hK 0 ⟨le_rfl,hT.le⟩)
  let c := stiffness x
  have hp (t : ℝ) : 0 < c t := stiffness_pos _ _
  have h1 (t : ℝ) : 1 ≤ c t := stiffness_ge _ _
  refine ⟨c 0 / Real.exp (-K * T),div_pos (hp 0) (Real.exp_pos _),?_⟩
  intro t ht n
  let E (s : ℝ) := z s n ^ 2 + c s * x s n ^ 2
  have ex (s : ℝ) : x s n ^ 2 + z s n ^ 2 ≤ E s := by
    rw [add_comm]
    exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) (h1 s))
  have en (s : ℝ) : 0 ≤ E s := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (ex s)
  have cx : ContinuousOn (fun s => x s n) (Ici 0) :=
    fun s h => (dx s h n).continuousWithinAt
  have cz : ContinuousOn (fun s => z s n) (Ici 0) :=
    fun s h => (dz s h n).continuousWithinAt
  have ec : ContinuousOn E (Icc 0 T) :=
    ((cz.pow 2).fun_add (hc.fun_mul (cx.pow 2))).mono Icc_subset_Ici_self
  let f (s : ℝ) := Real.exp (-K * s) * E s
  have fc : ContinuousOn f (Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul ec
  have fd (s : ℝ) (hs : s ∈ interior (Icc 0 T)) : ∃ d ≤ (0:ℝ), HasDerivAt f d s := by
    rw [interior_Icc] at hs
    have ux := (dx s hs.1.le n).hasDerivAt (Ici_mem_nhds hs.1)
    have uz := (dz s hs.1.le n).hasDerivAt (Ici_mem_nhds hs.1)
    have de : HasDerivAt E (g s * x s n ^ 2) s := by
      apply ((uz.fun_pow 2).fun_add ((dg s hs.1).fun_mul (ux.fun_pow 2))).congr_deriv
      push_cast
      unfold x
      ring
    have hle : g s * x s n ^ 2 ≤ K * E s := by
      have hk := (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hK s (Ioo_subset_Icc_self hs)))
      exact mul_le_mul hk ((le_add_of_nonneg_right (sq_nonneg _)).trans (ex s)) (sq_nonneg _) hK0
    refine ⟨_,?_,((hasDerivAt_id' s).const_mul (-K)).exp.fun_mul de⟩
    linarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (-K * s)).le]
  have ha : AntitoneOn f (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) fc ?_ ?_
    · intro s hs
      obtain ⟨d,_,h⟩ := fd s hs
      exact h.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d,hd,h⟩ := fd s hs
      exact h.deriv.le.trans hd
  have hl : Real.exp (-K * T) * E t ≤ E 0 := by
    calc
      _ ≤ f t := mul_le_mul_of_nonneg_right (Real.exp_monotone
          (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hK0))) (en t)
      _ ≤ f 0 := ha (left_mem_Icc.mpr hT.le) ht ht.1
      _ = _ := by simp [f]
  change x t n ^ 2 + z t n ^ 2 ≤ c 0 / _ * (x 0 n ^ 2 + z 0 n ^ 2)
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  refine (mul_le_mul_of_nonneg_left (ex t) (Real.exp_pos _).le).trans (hl.trans ?_)
  unfold E
  linarith only [le_mul_of_one_le_left (sq_nonneg (z 0 n)) (h1 0)]

theorem coeff_eq_ae {f g : ℝ → ℝ} (h : f =ᵐ[stringMeasure] g) :
    coeff f = coeff g := by
  funext n
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

/-- A string solution has a unique displacement on the closed interval
and a unique velocity as an element of real L². -/
theorem unique {z w : ℝ → ℝ → ℝ}
    (hs : StrongEvolution u v) (he : StringEvolution u v)
    (hs' : StrongEvolution z w) (he' : StringEvolution z w)
    (hu : u 0 =ᵐ[stringMeasure] z 0) (hv : v 0 =ᵐ[stringMeasure] w 0)
    (t : ℝ) (ht : 0 ≤ t) :
    EqOn (u t) (z t) (Icc 0 Real.pi) ∧ v t =ᵐ[stringMeasure] w t := by
  have hx : posModes u 0 = posModes z 0 := by
    funext n
    rw [posModes,posModes,coeff_eq_ae hu]
  have hy : velModes v 0 = velModes w 0 := coeff_eq_ae hv
  have hm := hs'.toGlobalModes he'
  rw [← hx, ← hy] at hm
  obtain ⟨hp,hq⟩ := (hs.toGlobalModes he).unique hm (hs.firstMoment 0 le_rfl) ht
  have ha := he t ht
  have hb := he' t ht
  refine ⟨?_,ae_of_coeff_eq ha.2.2.2.2.1 hb.2.2.2.2.1 (congrFun hq)⟩
  have h : u t =ᵐ[volume.restrict (Icc 0 Real.pi)] z t := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume)).symm]
    exact ae_of_coeff_eq ha.2.2.2.1 hb.2.2.2.1 fun n =>
      mul_left_cancel₀ (freq_ne_zero n) (congrFun hp n)
  apply Measure.eqOn_of_ae_eq h ha.1.continuousOn hb.1.continuousOn
  rw [interior_Icc,closure_Ioo Real.pi_pos.ne]

theorem energy (hs : StrongEvolution u v) (he : StringEvolution u v)
    (t : ℝ) (ht : 0 ≤ t) :
    modalEnergy 1 (posModes u) (velModes v) t =
      modalEnergy 1 (posModes u) (velModes v) 0 :=
  (hs.toGlobalModes he).conserved (hs.firstMoment 0 le_rfl) ht

end StrongEvolution

/-- Existence, propagation of the prescribed weight, conservation and
uniqueness in the global strong class in one statement. -/
theorem global_unique {φ f g : ℝ → ℝ} {r : ℝ} (hφ : IsWeight φ)
    (hdiv : ¬ FiniteWeight φ) (hr : 0 < r) (hd : InitialEnergy φ r f g) :
    ∃ u v : ℝ → ℝ → ℝ, u 0 =ᵐ[stringMeasure] f ∧ v 0 =ᵐ[stringMeasure] g ∧
      StringEvolution u v ∧ StrongEvolution u v ∧
      (∀ t ≥ 0, InitialEnergy φ r (u t) (v t)) ∧
      (∀ t ≥ 0, modalEnergy 1 (StrongEvolution.posModes u) (StrongEvolution.velModes v) t =
        modalEnergy 1 (StrongEvolution.posModes u) (StrongEvolution.velModes v) 0) ∧
      ∀ z w : ℝ → ℝ → ℝ, z 0 =ᵐ[stringMeasure] f → w 0 =ᵐ[stringMeasure] g →
        StringEvolution z w → StrongEvolution z w →
        ∀ t ≥ 0, EqOn (u t) (z t) (Icc 0 Real.pi) ∧ v t =ᵐ[stringMeasure] w t := by
  obtain ⟨u,v,hu,hv,he,hs,hw⟩ := global_weighted hφ hdiv hr hd
  exact ⟨u,v,hu,hv,he,hs,hw,hs.energy he,
    fun _ _ hz hw he' hs' => hs.unique he hs' he' (hu.trans hz.symm) (hv.trans hw.symm)⟩

end Kirchhoff.Weights
