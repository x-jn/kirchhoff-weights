module

public import Weights.EikonalFlow
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Transport of the canonical one-form

The flow is globally smooth after cutoff. Its variational equation
preserves the canonical pairing only near the base point. We restrict
simultaneously in the initial data and time before integrating that identity.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace Kirchhoff.Weights.Eikonal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : E × E → E × E} {Φ : (E × E) × ℝ → E × E} {a : E × E}

/-- Decompose a variation of both initial condition and travel time. -/
theorem split_variation (hφ : ContDiff ℝ ∞ Φ)
    (hd : ∀ z t, HasDerivAt (fun r => Φ (z, r)) (F (Φ (z, t))) t)
    (z v : E × E) (t b : ℝ) :
    fderiv ℝ Φ (z,t) (v,b) =
      fderiv ℝ (fun y => Φ (y,t)) z v + b • F (Φ (z,t)) := by
  have hs := hφ.differentiable (by simp) (z,t)
  have ht := SmoothFlow.fderiv_time (F := F) hs (hd z t)
  rw [show (v,b) = (v,(0:ℝ)) + b • ((0 : E × E),(1:ℝ)) by simp, map_add, map_smul,
    ht, SmoothFlow.fderiv_parameter hs]

/-- On each sufficiently short characteristic, the momentum paired with the
position part of a variation is independent of the time. -/
theorem invariant_pairing (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ Φ)
    (hzero : ∀ z, Φ (z,0) = z)
    (hd : ∀ z t, HasDerivAt (fun r => Φ (z, r)) (F (Φ (z, t))) t)
    (hcan : ∀ᶠ z in 𝓝 a, ∀ v : E × E,
      ⟪z.2, (fderiv ℝ F z v).1⟫ + ⟪(F z).2, v.1⟫ = 0) :
    ∀ᶠ w in 𝓝 (a,(0 : ℝ)), ∀ v : E × E,
      ⟪(Φ w).2, (fderiv ℝ (fun y => Φ (y,w.2)) w.1 v).1⟫ = ⟪w.1.2, v.1⟫ := by
  have hlim : Tendsto Φ (𝓝 (a,0)) (𝓝 a) := hφ.continuous.tendsto' _ _ (hzero a)
  obtain ⟨U, T, hoU, ha, hoT, ht, hut⟩ := mem_nhds_prod_iff'.mp (hlim.eventually hcan)
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.mp (hoT.mem_nhds ht)
  have hrect : U ×ˢ Metric.ball (0 : ℝ) r ∈ 𝓝 (a,0) :=
    prod_mem_nhds (hoU.mem_nhds ha) (Metric.ball_mem_nhds _ hr)
  filter_upwards [hrect] with w hw
  obtain ⟨x,t⟩ := w
  intro v
  let V : ℝ → E × E := fun s => fderiv ℝ (fun y => Φ (y,s)) x v
  let q : ℝ → ℝ := fun s => ⟪(Φ (x,s)).2, (V s).1⟫
  have hq (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) r) : HasDerivAt q 0 s := by
    have hm : (x,s) ∈ U ×ˢ T := ⟨hw.1, hrT hs⟩
    have hp : ⟪(Φ (x,s)).2, (fderiv ℝ F (Φ (x,s)) (V s)).1⟫ +
        ⟪(F (Φ (x,s))).2, (V s).1⟫ = 0 := hut hm (V s)
    have hv : HasDerivAt V (fderiv ℝ F (Φ (x,s)) (V s)) s :=
      SmoothFlow.hasDerivAt_variation_of_contDiffAt (G := Φ) (F := F)
        (hφ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
        (hF.differentiable (by simp) _) (Eventually.of_forall fun y => hd y s) v
    rw [← hp]
    exact (hasFDerivAt_snd.comp_hasDerivAt s (hd x s)).inner ℝ
      (hasFDerivAt_fst.comp_hasDerivAt s hv)
  have hconst : q t = q 0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℝ) r).isPreconnected
    (fun s hs => (hq s hs).differentiableAt.differentiableWithinAt)
    (fun {_} hs => (hq _ hs).deriv) hw.2 (Metric.mem_ball_self hr)
  have hinit : V 0 = v := by
    simp only [V, hzero]
    exact DFunLike.congr_fun (hasFDerivAt_id (𝕜 := ℝ) x).fderiv v
  change q t = ⟪x.2, v.1⟫
  rw [hconst]
  simp only [q, hzero, hinit]

/-- Launch characteristics from the affine hyperplane perpendicular to the
initial momentum. The launch time and tangent displacement are chosen so
that the position endpoint map has derivative the identity at zero. -/
theorem exists_launch_chart (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ Φ)
    (hzero : ∀ z, Φ (z,0) = z)
    (hd : ∀ z t, HasDerivAt (fun r => Φ (z, r)) (F (Φ (z, t))) t)
    (ha : ⟪a.2, (F a).1⟫ ≠ 0)
    (hcan : ∀ᶠ z in 𝓝 a, ∀ v : E × E,
      ⟪z.2, (fderiv ℝ F z v).1⟫ + ⟪(F z).2, v.1⟫ = 0) :
    ∃ (Y : E → E × E) (τ : E →L[ℝ] ℝ), ContDiff ℝ ∞ Y ∧ Y 0 = a ∧
      HasFDerivAt (fun v => (Y v).1) (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀ᶠ v in 𝓝 (0 : E), ∀ u,
        ⟪(Y v).2, fderiv ℝ (fun w => (Y w).1) v u⟫ =
          τ u * ⟪(Y v).2, (F (Y v)).1⟫ := by
  let τ : E →L[ℝ] ℝ := ⟪a.2, (F a).1⟫⁻¹ • innerSL ℝ a.2
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - τ.smulRight (F a).1
  let R : E →L[ℝ] (E × E) × ℝ := (P.prod 0).prod τ
  let B : E → (E × E) × ℝ := fun v => (a,0) + R v
  let Y := Φ ∘ B
  let X : E → E := fun v => (Y v).1
  have hb : ContDiff ℝ ∞ B := contDiff_const.add R.contDiff
  have hb0 : B 0 = (a,0) := by simp [B]
  have hy : ContDiff ℝ ∞ Y := hφ.comp hb
  have hy0 : Y 0 = a := by simp only [Y, Function.comp_apply, hb0, hzero]
  have hpx (u : E) : P u = u - τ u • (F a).1 := rfl
  have horth (u : E) : ⟪a.2, P u⟫ = 0 := by
    rw [hpx, inner_sub_right, real_inner_smul_right]
    change ⟪a.2, u⟫ - (⟪a.2, (F a).1⟫⁻¹ * ⟪a.2, u⟫) * ⟪a.2, (F a).1⟫ = 0
    field_simp
    ring
  have hdx (v u : E) :
      fderiv ℝ X v u =
        (fderiv ℝ (fun y => Φ (y,(B v).2)) (B v).1 (P u,0)).1 + τ u • (F (Y v)).1 := by
    have hB : HasFDerivAt B R v := R.hasFDerivAt.const_add (a,0)
    have hX := ((hφ.differentiable (by simp) _).hasFDerivAt.comp v hB).fst
    change fderiv ℝ (fun v => ((Φ ∘ B) v).1) v u = _
    rw [hX.fderiv]
    change (fderiv ℝ Φ ((B v).1,(B v).2) ((P u,0),τ u)).1 = _
    rw [split_variation hφ hd]
    rfl
  refine ⟨Y, τ, hy, hy0, ?_, ?_⟩
  · have hid : fderiv ℝ X 0 = ContinuousLinearMap.id ℝ E := by
      apply ContinuousLinearMap.ext
      intro u
      rw [hdx, hb0, hy0]
      have hz : (fun y => Φ (y,0)) = id := funext hzero
      simp only [hz, (hasFDerivAt_id (𝕜 := ℝ) a).fderiv,
        ContinuousLinearMap.id_apply, hpx, sub_add_cancel]
    exact hid ▸ (show HasFDerivAt X (fderiv ℝ X 0) 0 from
      (hy.fst.differentiable (by simp) _).hasFDerivAt)
  · have hlim : Tendsto B (𝓝 0) (𝓝 (a,0)) := hb.continuous.tendsto' _ _ hb0
    filter_upwards [hlim.eventually (invariant_pairing hF hφ hzero hd hcan)] with v hv
    intro u
    have hp : ⟪(Y v).2, (fderiv ℝ (fun y => Φ (y,(B v).2)) (B v).1 (P u,0)).1⟫ = 0 := by
      have h := hv (P u,0)
      have hs : (B v).1.2 = a.2 := by
        change a.2 + (0 : E) = a.2
        exact add_zero _
      rw [hs] at h
      exact h.trans (horth u)
    change ⟪(Y v).2, fderiv ℝ X v u⟫ = _
    rw [hdx, inner_add_right, hp, zero_add, real_inner_smul_right]

end Kirchhoff.Weights.Eikonal
