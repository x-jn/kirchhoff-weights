module

public import Damping.LocalDefs

@[expose] public section

/-!
# Simultaneous representatives for spectral solutions

Changing representatives at each time separately can destroy a modal
equation. We remove a single measurable spectral null set selected using
countably many time evaluations and obtain a jointly strongly measurable
representative with continuous paths.
-/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace Damping.Local

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- A continuous-in-time family measurable modulo null sets at each time
admits jointly measurable representatives equal at every time outside one
spectral null set. No separability of the codomain or finiteness of the
spectral measure is required. -/
theorem joint_representative {F : Type*} [NormedAddCommGroup F]
    {T : Type*} [TopologicalSpace T] [MetrizableSpace T]
    [MeasurableSpace T] [SecondCountableTopology T] [OpensMeasurableSpace T]
    {f : T → Y → F} (hm : ∀ t, AEStronglyMeasurable (f t) ν)
    (hc : ∀ᵐ y ∂ν, Continuous fun t => f t y) :
    ∃ U : T → Y → F, StronglyMeasurable (Function.uncurry U) ∧
      (∀ y, Continuous fun t => U t y) ∧ (∀ᵐ y ∂ν, ∀ t, U t y = f t y) := by
  have hT : StronglyMeasurable (id : T → T) := stronglyMeasurable_id
  let p := hT.approx
  let g := fun t => (hm t).mk (f t)
  have hgood : ∀ᵐ y ∂ν, (Continuous fun t => f t y) ∧
      ∀ n : ℕ, ∀ t : (p n).range, f t y = g t y := by
    refine hc.and (ae_all_iff.mpr fun n => ae_all_iff.mpr fun t => ?_)
    exact (hm (t : T)).ae_eq_mk
  obtain ⟨N, hN, hmN, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let U := fun t => Nᶜ.indicator (f t)
  have hU (y : Y) (hy : y ∈ Nᶜ) :
      (Continuous fun t => f t y) ∧ ∀ n : ℕ, ∀ t : (p n).range, f t y = g t y :=
    not_not.mp (fun h => hy (hN h))
  have hUc : ∀ y, Continuous fun t => U t y := by
    intro y
    by_cases hy : y ∈ Nᶜ
    · simpa only [U, indicator_of_mem hy] using (hU y hy).1
    · simpa only [U, indicator_of_notMem hy] using
        (continuous_const : Continuous fun _ : T => (0 : F))
  have hUm (t : T) : StronglyMeasurable (U t) := by
    have hUn (n : ℕ) : StronglyMeasurable (U (p n t)) := by
      have heq : U (p n t) = Nᶜ.indicator (g (p n t)) := by
        funext y
        by_cases hy : y ∈ Nᶜ
        · simp only [U, indicator_of_mem hy]
          exact (hU y hy).2 n ⟨p n t, SimpleFunc.mem_range_self _ _⟩
        · simp only [U, indicator_of_notMem hy]
      rw [heq]
      exact (hm _).stronglyMeasurable_mk.indicator hmN.compl
    refine stronglyMeasurable_of_tendsto atTop hUn ?_
    rw [tendsto_pi_nhds]
    exact fun y => ((hUc y).tendsto t).comp (hT.tendsto_approx t)
  refine ⟨U, stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hUc hUm,
    hUc, ?_⟩
  have hN' : ∀ᵐ y ∂ν, y ∈ Nᶜ := by
    simpa only [ae_iff, mem_compl_iff, not_not, ofPred_mem_eq] using hzero
  exact hN'.mono (fun _ hy t => indicator_of_mem hy _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ω g : Y → ℝ} {m : ℝ → ℝ} {J : Set ℝ} {a : ℝ} {u₀ v₀ : Y → E}
  {u v : ℝ → Y → E}

/-- The same exceptional set works for both components and all times. -/
theorem IsSolution.joint (h : IsSolution ν ω g m J a u₀ v₀ u v) :
    ∃ U : J → Y → E × E, StronglyMeasurable (Function.uncurry U) ∧
      (∀ y, Continuous fun t => U t y) ∧
      (∀ᵐ y ∂ν, ∀ t : J, U t y = (u t y, v t y)) := by
  refine joint_representative (f := fun t : J => fun y => (u t y, v t y))
    (fun t => (h.domain _ t.property).measU.prodMk (h.domain _ t.property).measV) ?_
  filter_upwards [h.modes] with y hy
  exact continuousOn_iff_continuous_domRestrict.mp
    ((HasDerivWithinAt.continuousOn hy.du).prodMk (HasDerivWithinAt.continuousOn hy.dv))

end Damping.Local
