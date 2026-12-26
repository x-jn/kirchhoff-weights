module

public import Damping.TerminalFamilyTransfer
public import Damping.TerminalFamilyGraph

@[expose] public section

/-!
# Maximality in an arbitrary representation of the Dirichlet Laplacian

A putative continuation may use a different spectral representation,
a different representative of each initial vector, or just the two
derivative equations on the graph spaces. No assertion is made about
weaker continuations.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Kirchhoff.Unified.Stage.WaitFamily
open Damping.Local Damping.Spectral Damping.SpectralTail MeasureTheory Set Filter

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {F : Dirichlet.H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ} {g : ℝ → ℝ} {T : ℝ}
    {P Q : ℝ → Dirichlet.H}

structure ModelSingularity (F : Dirichlet.H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ)
    (g : ℝ → ℝ) (T : ℝ) (P Q : ℝ → Dirichlet.H) : Prop where
  smooth : SmoothEvolution (Friction.powerOperator 1) F ξ (g ∘ ξ) T P Q
  graph : IsGraphSolution ν ξ (g ∘ ξ) (fun r => 1+r) (Ico 0 T) 0
    (F (P 0)) (F (Q 0)) (fun t => F (P t)) (fun t => F (Q t))
  blowup : OperatorBlowup F ξ T P Q
  unique : ∀ J : Set ℝ, J.OrdConnected → ∀ R S,
    Evolution F ξ (g ∘ ξ) (fun r => 1+r) J (P 0) (Q 0) R S →
    ∀ t ∈ Ico 0 T ∩ J, P t = R t ∧ Q t = S t
  no_evolution : ∀ J : Set ℝ, J.OrdConnected → T ∈ J →
    ¬ ∃ R S, Evolution F ξ (g ∘ ξ) (fun r => 1+r) J (P 0) (Q 0) R S
  no_modal : ∀ J : Set ℝ, J.OrdConnected → T ∈ J → ∀ f z : Y → ℝ,
    ⇑(F (P 0)) =ᵐ[ν] f → ⇑(F (Q 0)) =ᵐ[ν] z →
    ¬ ∃ x y, IsSolution ν ξ (g ∘ ξ) (fun r => 1+r) J 0 f z x y
  no_graph : ∀ J : Set ℝ, J.OrdConnected → T ∈ J → ∀ f z : Y → ℝ,
    ⇑(F (P 0)) =ᵐ[ν] f → ⇑(F (Q 0)) =ᵐ[ν] z →
    ¬ ∃ x y, IsGraphSolution ν ξ (g ∘ ξ) (fun r => 1+r) J 0 f z x y

private theorem model_unique (hF : Represents (Friction.powerOperator 1) F ξ)
    (hg : ∀ n, 0 ≤ g (freq n))
    (hs : SmoothEvolution (Friction.powerOperator 1) F ξ (g ∘ ξ) T P Q)
    (J : Set ℝ) (hJ : J.OrdConnected) (R S : ℝ → Dirichlet.H)
    (hc : Evolution F ξ (g ∘ ξ) (fun r => 1+r) J (P 0) (Q 0) R S)
    (t : ℝ) (ht : t ∈ Ico 0 T ∩ J) : P t = R t ∧ Q t = S t := by
  obtain ⟨x,y,hxy,he⟩ := hs.solution.modal
  obtain ⟨w,z,hwz,hf⟩ := hc.modal
  have eq (n : ℕ) := (sineRestriction_freq g n).symm
  obtain ⟨hm,b,hb,hl⟩ := Powers.string_law
  have hu := replace_modal_damping hF eq hxy ordConnected_Ico Ico_subset_Ici_self hm.continuousOn
  have hi : Icc 0 t ⊆ J := hJ.out hwz.start ht.2
  have hv := replace_modal_damping hF eq (hwz.restrictTo hi (left_mem_Icc.mpr ht.1.1))
    ordConnected_Icc Icc_subset_Ici_self hm.continuousOn
  have hh := hu.unique hv hF.1 hF.2.1 (fun _ => restriction_nonneg hg _)
    hm hb hl ordConnected_Ico ordConnected_Icc
  have hq : ∀ᵐ i ∂ν, x t i = w t i ∧ y t i = z t i :=
    hh.mono fun _ h => h t ⟨ht.1,right_mem_Icc.mpr ht.1.1⟩ ht.1.1
  constructor
  · apply F.injective
    apply Lp.ext
    filter_upwards [(he t ht.1).1,(hf t ht.2).1,hq] with i he' hf' hi'
    exact he'.trans (hi'.1.trans hf'.symm)
  apply F.injective
  apply Lp.ext
  filter_upwards [(he t ht.1).2,(hf t ht.2).2,hq] with i he' hf' hi'
  exact he'.trans (hi'.2.trans hf'.symm)

theorem model_singularity (hF : Represents (Friction.powerOperator 1) F ξ)
    (hg : ∀ n, 0 ≤ g (freq n))
    (hs : SmoothEvolution (Friction.powerOperator 1) sineModel freq (g ∘ freq) T P Q)
    (hb : OperatorBlowup sineModel freq T P Q) : ModelSingularity F ξ g T P Q := by
  have hV := sine_transport hF hg hs
  have hB := hb.change_model sineModel_represents hF (Friction.powerOperator_selfAdjoint 1)
    laplacian_nonnegative
  have h₀ := left_mem_Icc.mpr hb.1.le
  have hT := right_mem_Icc.mpr hb.1.le
  have hno (J : Set ℝ) (hJ : J.OrdConnected) (ht : T ∈ J) (f z : Y → ℝ)
      (hf : ⇑(F (P 0)) =ᵐ[ν] f) (hz : ⇑(F (Q 0)) =ᵐ[ν] z) :
      ¬ ∃ x y, IsSolution ν ξ (g ∘ ξ) (fun r => 1+r) J 0 f z x y := by
    rintro ⟨x,y,hw⟩
    have hi : Icc 0 T ⊆ J := hJ.out hw.start ht
    have hw' := (hw.change_initial hf.symm hz.symm).restrictTo hi h₀
    have hu := replace_modal_damping hF (fun n => (sineRestriction_freq g n).symm) hw'
      ordConnected_Icc Icc_subset_Ici_self Powers.string_law.1.continuousOn
    obtain ⟨R,S,hRS,_⟩ := hF.lift (p := P 0) (q := Q 0) hu ordConnected_Icc
    have he := hs.solution
    rw [← restriction_comp g] at he
    exact hb.no_evolution he sineModel_represents hF (Friction.powerOperator_selfAdjoint 1)
      laplacian_nonnegative ((measurable_sineRestriction g).comp measurable_subtypeVal)
      (fun x _ => restriction_nonneg hg x) Powers.string_law ordConnected_Icc hT ⟨R,S,hRS⟩
  refine ⟨hV,hV.graph,hB,model_unique hF hg hV,?_,hno,?_⟩
  · rintro J hJ ht ⟨R,S,hRS⟩
    obtain ⟨x,y,hxy,_⟩ := hRS.modal
    exact hno J hJ ht _ _ EventuallyEq.rfl EventuallyEq.rfl ⟨x,y,hxy⟩
  rintro J hJ ht f z hf hz ⟨x,y,hw⟩
  have hi : Icc 0 T ⊆ J := hJ.out hw.start ht
  have hw' : IsGraphSolution ν ξ (g ∘ ξ) (fun r => 1+r) (Icc 0 T) 0
      (F (P 0)) (F (Q 0)) x y :=
    ⟨h₀,hw.initialU.trans hf.symm,hw.initialV.trans hz.symm,fun t h => hw.domain t (hi h),
      fun t h => (hw.cont t (hi h)).mono_left (nhdsWithin_mono _ hi),
      hw.motion.restrict le_rfl hi⟩
  obtain ⟨u,v,huv,_⟩ := graph_to_modal hF hg ordConnected_Icc Icc_subset_Ici_self hw'
  exact hno _ ordConnected_Icc hT _ _ EventuallyEq.rfl EventuallyEq.rfl ⟨u,v,huv⟩

end Damping.Terminal
