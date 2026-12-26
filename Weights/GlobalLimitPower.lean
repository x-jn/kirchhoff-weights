module

public import Weights.GlobalLimitPhysical

@[expose] public section

/-!
# Equivalence with real power curves and uniqueness in that class

The converse uses the inverse sine series for the displacement. The
quarter-power graph equation recovers the scalar acceleration of every
velocity coefficient. No smooth test basis or choice of continuous
velocity representative is assumed.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory Dirichlet Physical
open scoped Topology lp RealInnerProductSpace

variable {U V R X Y Q P : ℝ → H} {u v : ℝ → ℝ → ℝ}

namespace PowerEvolution

theorem higher (h : PowerEvolution U V R X Y Q P) (t : ℝ) (ht : 0 ≤ t) :
    Power (1/4) (R t) (X t) := by
  have p := (h.powers t ht).2.1
  rw [show (3:ℝ)/4 = 1/4 + 1/2 by norm_num] at p
  obtain ⟨z,hz,h'⟩ := (diagonal_add_iff (by norm_num : (0:ℝ) ≤ 1/4)).mp p
  rw [(h.powers t ht).1.singleValued hz]
  exact h'

theorem reprR (h : PowerEvolution U V R X Y Q P) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    sineBasis.repr (R t) n = freq n * sineBasis.repr (U t) n :=
  half_iff.mp (h.powers t ht).1 n

theorem reprX (h : PowerEvolution U V R X Y Q P) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    sineBasis.repr (X t) n = Real.sqrt (freq n) * (freq n * sineBasis.repr (U t) n) := by
  rw [quarter_iff.mp (h.higher t ht),h.reprR t ht]

theorem reprV (h : PowerEvolution U V R X Y Q P) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    sineBasis.repr (V t) n = Real.sqrt (freq n) * sineBasis.repr (P t) n :=
  quarter_iff.mp (h.powers t ht).2.2.2.2 n

theorem norm_R (h : PowerEvolution U V R X Y Q P) (t : ℝ) (ht : 0 ≤ t)
    {f : ℝ → ℝ} (ha : U t =ᵐ[stringMeasure] f) :
    ‖R t‖ ^ 2 = ∑' n, (freq n * coeff f n) ^ 2 := by
  rw [← (hasSum_repr_sq sineBasis (R t)).tsum_eq]
  simp only [h.reprR t ht,ae_repr ha]

theorem strong (h : PowerEvolution U V R X Y Q P)
    (ha : ∀ t ≥ 0, U t =ᵐ[stringMeasure] u t ∧ V t =ᵐ[stringMeasure] v t) :
    StrongEvolution u v := by
  obtain ⟨_,_,_,cx,cy,cq,cp⟩ := h.continuous
  refine ⟨toSine ∘ X,toSine ∘ Y,toSine ∘ Q,toSine ∘ P,?_,?_,?_,?_,
    toSine.continuous.comp_continuousOn cx,toSine.continuous.comp_continuousOn cy,
    toSine.continuous.comp_continuousOn cq,toSine.continuous.comp_continuousOn cp,
    fun t ht => toSine.hasFDerivAt.comp_hasDerivWithinAt t (h.quarter t ht),?_⟩
  · intro t ht n
    change sineBasis.repr (X t) n = _
    rw [h.reprX t ht,ae_repr (ha t ht).1]
  · intro t ht n
    change sineBasis.repr (Y t) n = _
    rw [quarter_iff.mp (h.powers t ht).2.2.1,ae_repr (ha t ht).2]
  · intro t ht n
    change sineBasis.repr (Q t) n = freq n * coeff (u t) n / _
    rw [quarter_iff.mp (h.powers t ht).2.2.2.1,ae_repr (ha t ht).1,div_sqrt]
  · intro t ht n
    change sineBasis.repr (P t) n = coeff (v t) n / _
    rw [← ae_repr (ha t ht).2,h.reprV t ht,mul_div_cancel_left₀ _
      (Real.sqrt_pos.mpr (freq_pos n)).ne']
  · intro t ht
    rw [← h.norm_R t ht (ha t ht).1]
    exact (toSine.hasFDerivAt.comp_hasDerivWithinAt t (h.dual t ht)).congr_deriv (map_smul _ _ _)

private def coordinate (n : ℕ) : H →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).comp toSine

theorem spectral_dynamics (h : PowerEvolution U V R X Y Q P) (t : ℝ) (ht : 0 ≤ t)
    (n : ℕ) :
    HasDerivWithinAt (fun s => sineBasis.repr (U s) n) (sineBasis.repr (V t) n) (Ici 0) t ∧
    HasDerivWithinAt (fun s => sineBasis.repr (V s) n)
      (-(1 + ‖R t‖ ^ 2) * freq n ^ 2 * sineBasis.repr (U t) n) (Ici 0) t := by
  refine ⟨(coordinate n).hasFDerivAt.comp_hasDerivWithinAt t (h.displacement t ht),?_⟩
  have hd := ((coordinate n).hasFDerivAt.comp_hasDerivWithinAt t (h.dual t ht)).const_mul
    (Real.sqrt (freq n))
  rw [map_smul,smul_eq_mul] at hd
  have he : Real.sqrt (freq n) * (-(1 + ‖R t‖ ^ 2) * coordinate n (X t)) =
      -(1 + ‖R t‖ ^ 2) * freq n ^ 2 * sineBasis.repr (U t) n := by
    change Real.sqrt (freq n) * (-(1 + ‖R t‖ ^ 2) * sineBasis.repr (X t) n) = _
    rw [h.reprX t ht,mul_left_comm,← mul_assoc (Real.sqrt (freq n)),
      ← sq,Real.sq_sqrt (freq_pos n).le]
    ring
  exact (hd.congr_deriv he).congr (fun s hs => h.reprV s hs n) (h.reprV t ht n)

/-- Every power-space solution admits actual string representatives
that satisfy the normalized modal equation. -/
theorem canonical (h : PowerEvolution U V R X Y Q P) :
    ∃ u v : ℝ → ℝ → ℝ, (∀ t ≥ 0, U t =ᵐ[stringMeasure] u t ∧ V t =ᵐ[stringMeasure] v t) ∧
      StringEvolution u v ∧ StrongEvolution u v := by
  let u (t : ℝ) := Kirchhoff.displacement (sineBasis.repr (R t))
  let v (t : ℝ) := (V t : ℝ → ℝ)
  have sm (t : ℝ) := displacement_summable (hasSum_repr_sq sineBasis (R t)).summable
  have hc (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : coeff (u t) n = sineBasis.repr (U t) n := by
    change coeff (sineSeries (fun n => sineBasis.repr (R t) n / freq n)) n = _
    rw [coeff_sineSeries (sm t),h.reprR t ht,mul_div_cancel_left₀ _ (freq_ne_zero n)]
  have hu (t : ℝ) (ht : 0 ≤ t) : U t =ᵐ[stringMeasure] u t :=
    ae_of_coeff_eq (Lp.memLp _) (memLp_sineSeries (sm t))
      fun n => (sineBasis_repr _ n).symm.trans (hc t ht n).symm
  have ha (t : ℝ) (ht : 0 ≤ t) : U t =ᵐ[stringMeasure] u t ∧ V t =ᵐ[stringMeasure] v t :=
    ⟨hu t ht,Filter.EventuallyEq.rfl⟩
  refine ⟨u,v,ha,?_,h.strong ha⟩
  intro t ht
  refine ⟨continuous_sineSeries (sm t),displacement_zero _,displacement_pi _,
    memLp_sineSeries (sm t),Lp.memLp _,?_,?_⟩
  · apply (hasSum_repr_sq sineBasis (R t)).summable.congr
    intro n
    rw [hc t ht,h.reprR t ht]
  intro n
  obtain ⟨dU,dV⟩ := h.spectral_dynamics t ht n
  constructor
  · rw [← ae_repr (ha t ht).2]
    exact dU.congr (fun s hs => hc s hs n) (hc t ht n)
  · rw [hc t ht,← h.norm_R t ht (hu t ht)]
    exact dV.congr (fun s hs => (ae_repr (ha s hs).2 n).symm) (ae_repr (ha t ht).2 n).symm

theorem conserved (h : PowerEvolution U V R X Y Q P) (t : ℝ) (ht : 0 ≤ t) :
    ‖V t‖ ^ 2 + ‖R t‖ ^ 2 + (‖R t‖ ^ 2)^2 / 2 =
      ‖V 0‖ ^ 2 + ‖R 0‖ ^ 2 + (‖R 0‖ ^ 2)^2 / 2 := by
  obtain ⟨u,v,ha,he,hs⟩ := h.canonical
  have hV (s : ℝ) (hs : 0 ≤ s) : ‖V s‖ ^ 2 = ∑' n, coeff (v s) n ^ 2 := by
    rw [← (hasSum_repr_sq sineBasis (V s)).tsum_eq]
    simp only [ae_repr (ha s hs).2]
  rw [hV t ht,hV 0 le_rfl,h.norm_R t ht (ha t ht).1,h.norm_R 0 le_rfl (ha 0 le_rfl).1]
  simpa only [modalEnergy,modalStrain,one_mul,StrongEvolution.posModes,StrongEvolution.velModes]
    using hs.energy he t ht

theorem unique {U' V' R' X' Y' Q' P' : ℝ → H}
    (h : PowerEvolution U V R X Y Q P) (h' : PowerEvolution U' V' R' X' Y' Q' P')
    (hU : U 0 = U' 0) (hV : V 0 = V' 0) (t : ℝ) (ht : 0 ≤ t) :
    U t = U' t ∧ V t = V' t := by
  obtain ⟨u,v,ha,he,hs⟩ := h.canonical
  obtain ⟨u',v',ha',he',hs'⟩ := h'.canonical
  have hu := (ha 0 le_rfl).1
  have hv := (ha 0 le_rfl).2
  rw [hU] at hu
  rw [hV] at hv
  obtain ⟨hx,hy⟩ := hs.unique he hs' he' (hu.symm.trans (ha' 0 le_rfl).1)
    (hv.symm.trans (ha' 0 le_rfl).2) t ht
  have h₁ : u t =ᵐ[stringMeasure] u' t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx'
    exact hx (Ioo_subset_Icc_self hx')
  exact ⟨Lp.ext ((ha t ht).1.trans (h₁.trans (ha' t ht).1.symm)),
    Lp.ext ((ha t ht).2.trans (hy.trans (ha' t ht).2.symm))⟩

end PowerEvolution

/-- The modal and graph formulations have exactly the same solvability
condition, for the given initial L² representatives. -/
theorem globalString_iff_powerEvolution {f g : ℝ → ℝ} :
    GlobalString f g ↔ ∃ U V R X Y Q P : ℝ → H,
      U 0 =ᵐ[stringMeasure] f ∧ V 0 =ᵐ[stringMeasure] g ∧ PowerEvolution U V R X Y Q P := by
  constructor
  · rintro ⟨u,v,hu,hv,he,hs⟩
    obtain ⟨U,V,R,X,Y,Q,P,ha,h⟩ := hs.physical he
    exact ⟨U,V,R,X,Y,Q,P,(ha 0 le_rfl).1.trans hu,(ha 0 le_rfl).2.trans hv,h⟩
  · rintro ⟨U,V,R,X,Y,Q,P,hU,hV,h⟩
    obtain ⟨u,v,ha,he,hs⟩ := h.canonical
    exact ⟨u,v,(ha 0 le_rfl).1.symm.trans hU,(ha 0 le_rfl).2.symm.trans hV,he,hs⟩

/-- Real L² global existence with weighted propagation, energy
conservation and the pivot-dual equation tested on the full domain. -/
theorem global_physical {φ f g : ℝ → ℝ} {r : ℝ} (hφ : IsWeight φ)
    (hdiv : ¬ FiniteWeight φ) (hr : 0 < r) (hd : InitialEnergy φ r f g) :
    ∃ U V R X Y Q P : ℝ → H, U 0 =ᵐ[stringMeasure] f ∧ V 0 =ᵐ[stringMeasure] g ∧
      PowerEvolution U V R X Y Q P ∧ (∀ t ≥ 0, InitialEnergy φ r (U t) (V t)) ∧
      (∀ t ≥ 0, ‖V t‖ ^ 2 + ‖R t‖ ^ 2 + (‖R t‖ ^ 2)^2 / 2 =
        ‖V 0‖ ^ 2 + ‖R 0‖ ^ 2 + (‖R 0‖ ^ 2)^2 / 2) ∧
      ∀ t ≥ 0, ∀ z w : H, Power (1/4) z w →
        HasDerivWithinAt (fun s => ⟪V s,z⟫) (-(1 + ‖R t‖ ^ 2) * ⟪X t,w⟫) (Ici 0) t := by
  obtain ⟨u,v,hu,hv,he,hs,hw⟩ := global_weighted hφ hdiv hr hd
  obtain ⟨U,V,R,X,Y,Q,P,ha,h⟩ := hs.physical he
  refine ⟨U,V,R,X,Y,Q,P,(ha 0 le_rfl).1.trans hu,(ha 0 le_rfl).2.trans hv,h,?_,
    h.conserved,fun t ht _ _ => h.test t ht⟩
  intro t ht
  refine ⟨Lp.memLp _,Lp.memLp _,?_⟩
  rw [StrongEvolution.coeff_eq_ae (ha t ht).1,StrongEvolution.coeff_eq_ae (ha t ht).2]
  exact (hw t ht).2.2

end Kirchhoff.Weights

