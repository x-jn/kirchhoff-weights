module

public import Damping.SpectralEquation
public import Damping.LocalGraphSolution
public import Damping.LocalMotionUnique

@[expose] public section

/-!
# Every smooth spectral trajectory solves the graph-space equation

The ambient strong acceleration already exists. Applying the bounded
dual-coordinate multiplier to this acceleration avoids any extra
growth or measurability assumption on the damping.
-/

noncomputable section
namespace Damping.Spectral

open MeasureTheory Set Filter Damping.Local

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ξ : Y → ℝ}

private theorem dual_map (ν : Measure Y) (hξ : Measurable ξ) (hn : ∀ y, 0 ≤ ξ y) :
    ∃ M : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν,
      ∀ x : Lp ℝ 2 ν, ⇑(M x) =ᵐ[ν] (fun y => minusQuarter (ξ y) • x y) := by
  let f (y : Y) := minusQuarter (ξ y)
  have hf : Measurable f :=
    (measurable_const.add hξ : Measurable (fun y => 1 + ξ y)).sqrt.inv
  have hb (x : Lp ℝ 2 ν) (y : Y) : ‖f y • x y‖ ≤ ‖x y‖ := by
    obtain ⟨hp,h1,_⟩ := Motion.minusQuarter_properties (hn y)
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have hm (x : Lp ℝ 2 ν) : MemLp (fun y => f y • x y) 2 ν :=
    (Lp.memLp x).of_le (hf.aestronglyMeasurable.smul (Lp.memLp x).aestronglyMeasurable)
      (Eventually.of_forall (hb x))
  let B (x : Lp ℝ 2 ν) := (hm x).toLp _
  have hB (x : Lp ℝ 2 ν) : ⇑(B x) =ᵐ[ν] (fun y => f y • x y) := (hm x).coeFn_toLp
  let L : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν := {
    toFun := B
    map_add' := by
      intro x z
      apply Lp.ext
      filter_upwards [hB (x+z),hB x,hB z,Lp.coeFn_add x z,Lp.coeFn_add (B x) (B z)]
        with y h1 h2 h3 h4 h5
      rw [h5,Pi.add_apply,h1,h2,h3,h4,Pi.add_apply,smul_add]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [hB (c • x),hB x,Lp.coeFn_smul c x,Lp.coeFn_smul c (B x)]
        with y h1 h2 h3 h4
      simp only [RingHom.id_apply,h4,Pi.smul_apply,h1,h2,h3]
      exact smul_comm _ _ _ }
  have hL (x : Lp ℝ 2 ν) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    change ‖B x‖ ≤ ‖x‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hB x] with y hy
    rw [hy]
    exact hb x y
  exact ⟨L.mkContinuous 1 hL,hB⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H} {g : Y → ℝ} {T : ℝ} {P Q : ℝ → H}

theorem SmoothEvolution.graph (h : SmoothEvolution A U ξ g T P Q) :
    IsGraphSolution ν ξ g (fun s => 1+s) (Ico 0 T) 0 (U (P 0)) (U (Q 0))
      (fun t => U (P t)) (fun t => U (Q t)) := by
  obtain ⟨x,y,hs,hxy⟩ := h.solution.modal
  obtain ⟨_,_,_,he,_⟩ := h.equations
  obtain ⟨_,_,Z,_,_,_,hZ⟩ := he.acceleration
  obtain ⟨M,hM⟩ := dual_map ν h.representation.1 h.representation.2.1
  let L := U.toLinearIsometry.toContinuousLinearMap
  have hx : IsGraphSolution ν ξ g (fun s => 1+s) (Ico 0 T) 0 (U (P 0)) (U (Q 0)) x y := by
    refine ⟨hs.start,hs.modes.mono fun _ hi => hi.initialU,hs.modes.mono fun _ hi => hi.initialV,
      hs.domain,hs.cont,L ∘ P,L ∘ Q,M ∘ L ∘ Q,M ∘ L ∘ Z,fun t ht => ?_⟩
    have hd := (hZ t ht).2.2.1
    have hz : ⇑(U (Z t)) =ᵐ[ν] fun i => acc (ξ i) (g i)
        (1 + Local.strain ν ξ (x t)) (x t i) (y t i) :=
      derivative_ae ht (fun s hs' => (hxy s hs').2) hd
        (hs.modes.mono fun _ hi => hi.dv t ht)
    refine ⟨L.hasFDerivAt.comp_hasDerivWithinAt t (he.derivative _ ht),
      M.hasFDerivAt.comp_hasDerivWithinAt t (L.hasFDerivAt.comp_hasDerivWithinAt t hd),
      (hxy t ht).1,(hxy t ht).2,(hM (U (Q t))).trans ?_,(hM (U (Z t))).trans ?_⟩
    · filter_upwards [(hxy t ht).2] with i hi
      rw [hi]
    · filter_upwards [hz] with i hi
      rw [hi]
  exact hx.congr (fun t ht => ⟨(hxy t ht).1.symm,(hxy t ht).2.symm⟩)

end Damping.Spectral
