module

public import Kirchhoff.Gevrey.MovingSpectrumAlgebra
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Uniform local bounds for the moving spectral parameters

The neighbourhood is taken in the full operator space. The algebraic
step identities are then used on its determinant-one slice. This permits
the same derivative estimates to control both genuine returns and their
perturbations.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.Directions Filter
open scoped Topology

variable {U W V : Op}

private def traceLin : Op →ₗ[ℝ] ℝ where
  toFun := Elliptic.tr
  map_add' A B := by simp only [Elliptic.tr, ContinuousLinearMap.toLinearMap_add, map_add]
  map_smul' a A := by simp only [Elliptic.tr, ContinuousLinearMap.toLinearMap_smul, map_smul,
    RingHom.id_apply]

theorem contDiff_tr : ContDiff ℝ 1 (Elliptic.tr (E := Plane)) :=
  traceLin.toContinuousLinearMap.contDiff

theorem contDiffAt_angle (h : |Elliptic.tr U| < 2) :
    ContDiffAt ℝ 1 (Elliptic.angle (E := Plane)) U := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  exact (Real.contDiffAt_arccos (x := Elliptic.tr U / 2)
    (by linarith) (by linarith)).comp U (contDiff_tr.contDiffAt.div_const 2)

theorem contDiffAt_J (h : |Elliptic.tr U| < 2) :
    ContDiffAt ℝ 1 (Elliptic.J (E := Plane)) U := by
  have hp : 0 < Real.sin (Elliptic.angle U) := by
    rw [Elliptic.angle, Real.sin_arccos, Real.sqrt_pos]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  have ha := contDiffAt_angle h
  exact (ha.sin.inv hp.ne').smul
    (contDiffAt_id.sub (ha.cos.smul (contDiffAt_const (c := (1:Op)))))

theorem contDiffAt_root (h : 2 < |Elliptic.tr U|) : ContDiffAt ℝ 1 root U := by
  have ht := contDiff_tr.contDiffAt (x := U)
  have hs : ContDiffAt ℝ 1 (fun W : Op => Real.sqrt ((Elliptic.tr W)^2 - 4)) U :=
    ((ht.pow 2).sub contDiffAt_const).sqrt
      (show (Elliptic.tr U)^2 - 4 ≠ 0 from by nlinarith [sq_abs (Elliptic.tr U)])
  rcases lt_abs.mp h with hp | hn
  · apply ((ht.add hs).div_const 2).congr_of_eventuallyEq
    filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hp)] with W hW
    simp only [root, ite_eq_left hW]
  · have hn' : Elliptic.tr U < -2 := by linarith
    apply ((ht.sub hs).div_const 2).congr_of_eventuallyEq
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hn')] with W hW
    simp only [root, ite_eq_right (show ¬2 < Elliptic.tr W from by linarith), ite_eq_left hW]

theorem contDiffAt_proj (h : 2 < |Elliptic.tr U|) : ContDiffAt ℝ 1 proj U := by
  have hr := contDiffAt_root h
  have hi := hr.inv (root_ne_zero U)
  have hd : root U - (root U)⁻¹ ≠ 0 := sub_ne_zero.mpr fun he =>
    (ne_of_gt ((Products.root_small (root_hyp h).1).trans (root_hyp h).1)) (congrArg abs he)
  exact ((hr.sub hi).inv hd).smul
    (contDiffAt_id.sub (hi.smul (contDiffAt_const (c := (1:Op)))))

/-- A common local bound for two smooth maps and any given open condition. -/
private theorem box {f : Op → Op} {g : Op → ℝ} {P : Op → Prop}
    (hf : ContDiffAt ℝ 1 f U) (hg : ContDiffAt ℝ 1 g U) (hp : ∀ᶠ W in 𝓝 U, P W) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧
      (∀ {W : Op}, ‖W - U‖ ≤ δ → P W) ∧
      (∀ {W : Op}, ‖W - U‖ ≤ δ → 1 + ‖f W‖ ≤ C) ∧
      (∀ {W V : Op}, ‖W - U‖ ≤ δ → ‖V - U‖ ≤ δ → ‖f W - f V‖ ≤ C * ‖W - V‖) ∧
      (∀ {W V : Op}, ‖W - U‖ ≤ δ → ‖V - U‖ ≤ δ → |g W - g V| ≤ C * ‖W - V‖) := by
  obtain ⟨K,S,hS,hK⟩ := hf.exists_lipschitzOnWith
  obtain ⟨B,T,hT,hB⟩ := hg.exists_lipschitzOnWith
  have hb : ∀ᶠ W in 𝓝 U, ‖f W‖ < ‖f U‖ + 1 :=
    hf.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
  have hn : ∀ᶠ W in 𝓝 U, W ∈ S ∧ W ∈ T ∧ P W ∧ ‖f W‖ < ‖f U‖ + 1 := by
    filter_upwards [hS,hT,hp,hb] with W hs ht hw h
    exact ⟨hs,ht,hw,h⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  have hs {W : Op} (hw : ‖W - U‖ ≤ δ) :
      W ∈ S ∧ W ∈ T ∧ P W ∧ ‖f W‖ < ‖f U‖ + 1 :=
    hsub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw))
  let C := (K : ℝ) + (B : ℝ) + ‖f U‖ + 2
  have h1 : (K : ℝ) ≤ C := by dsimp [C]; linarith [B.coe_nonneg, norm_nonneg (f U)]
  have h2 : (B : ℝ) ≤ C := by dsimp [C]; linarith [K.coe_nonneg, norm_nonneg (f U)]
  refine ⟨δ,C,hδ,?_,fun {_} hw => (hs hw).2.2.1,?_,?_,?_⟩
  · dsimp [C]
    linarith [K.coe_nonneg,B.coe_nonneg,norm_nonneg (f U)]
  · intro W hw
    dsimp [C]
    linarith [K.coe_nonneg,B.coe_nonneg,(hs hw).2.2.2]
  · intro W V hw hv
    have h := hK.dist_le_mul W (hs hw).1 V (hs hv).1
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  · intro W V hw hv
    have h := hB.dist_le_mul W (hs hw).2.1 V (hs hv).2.1
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

theorem norm_turn_sub (A B : Op) (t : ℝ) :
    ‖Elliptic.turn A t - Elliptic.turn B t‖ ≤ ‖A-B‖ := by
  rw [Elliptic.turn, Elliptic.turn, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

theorem elliptic_box (h : |Elliptic.tr U| < 2) : ∃ δ C : ℝ, EllipticBox U δ C := by
  have hs : ∀ᶠ W in 𝓝 U, |Elliptic.tr W| < 2 :=
    contDiff_tr.continuous.continuousAt.abs.eventually (gt_mem_nhds h)
  obtain ⟨δ,C,hδ,hC,hyp,hb,hl,ha⟩ := box (contDiffAt_J h) (contDiffAt_angle h) hs
  have he {W : Op} (hw : ‖W-U‖ ≤ δ) (hd : W.det = 1) : Elliptic.Hyp W := ⟨hd, hyp hw⟩
  exact ⟨δ,C,hδ,hC,hyp,fun {_} hw => root_one (hyp hw).le,
    fun {_} hw hd => (he hw hd).turn_eq,
    fun {_} hw hd t s => (Elliptic.turn_add ((he hw hd).J_sq finrank_euclideanSpace_fin) t s).symm,
    fun {_} hw t => (Elliptic.norm_turn_le _ _).trans (hb hw),
    fun {_ _} hw hv t => (norm_turn_sub _ _ t).trans (hl hw hv),ha⟩

theorem split_eq (W : Op) (t : ℝ) :
    split W t = (1-t) • proj W + t • (1:Op) := by
  apply ContinuousLinearMap.ext
  intro x
  change proj W x + t • (x - proj W x) = (1-t) • proj W x + t • x
  rw [sub_smul, one_smul, smul_sub]
  abel

theorem norm_split_le (W : Op) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖split W t‖ ≤ 1 + ‖proj W‖ := by
  rw [split_eq, add_comm 1]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1))
    ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
      (ContinuousLinearMap.opNorm_le_bound _ one_pos.le (fun x => by simp)))

theorem norm_split_sub (W V : Op) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖split W t - split V t‖ ≤ ‖proj W - proj V‖ := by
  have hsub : (1-t) • proj W - (1-t) • proj V = (1-t) • (proj W - proj V) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (smul_sub (1-t) (proj W x) (proj V x)).symm
  rw [split_eq, split_eq, add_sub_add_right_eq_sub, hsub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)

theorem hyperbolic_box (h : 2 < |Elliptic.tr U|) :
    ∃ δ C q : ℝ, HyperbolicBox U δ C q := by
  have hr := contDiffAt_root h
  have hs : ∀ᶠ W in 𝓝 U, 2 < |Elliptic.tr W| :=
    contDiff_tr.continuous.continuousAt.abs.eventually (lt_mem_nhds h)
  have ht := Products.root_small_sq (root_hyp h).1
  obtain ⟨q,hq,hq'⟩ := exists_between ht
  have hv : ∀ᶠ W in 𝓝 U, (root W)⁻¹ ^ 2 < q :=
    ((hr.inv (root_ne_zero U)).pow 2).continuousAt.eventually (gt_mem_nhds hq)
  obtain ⟨δ,C,hδ,hC,hyp,hb,hl,ha⟩ := box (contDiffAt_proj h) hr (hs.and hv)
  exact ⟨δ,C,q,hδ,hC,(sq_nonneg _).trans hq.le,hq',
    fun {_} hw => (hyp hw).1, fun {_} hw => (root_hyp (hyp hw).1).1,
    fun {_} hw => (hyp hw).2.le,fun {_} hw hd => (proj_properties (hyp hw).1 hd).2.2.2,
    fun {_} hw hd => split_mul (hyp hw).1 hd,
    fun {_} hw _ ht => (norm_split_le _ ht).trans (hb hw),
    fun {_ _} hw hv _ ht => (norm_split_sub _ _ ht).trans (hl hw hv), ha⟩

end Kirchhoff.Gevrey.MovingSpectrum
