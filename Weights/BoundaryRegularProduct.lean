module

public import Weights.BoundaryRegularMultiplier

/-!
# Canonical multiplication operators and their action on tests
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {a : Space d → ℝ}

/-- The operator of multiplication by a bounded coefficient on Ω.
We characterize it on representatives using the next lemma. -/
def mult (Ω : Set (Space d)) (a : Space d → ℝ) : H Ω →L[ℝ] H Ω := by
  classical
  exact if h : ∃ M : H Ω →L[ℝ] H Ω, ∀ v : H Ω,
      M v =ᵐ[μ Ω] (fun x => a x * v x) then h.choose else 0

private theorem mult_eq {M : H Ω →L[ℝ] H Ω}
    (h : ∀ v : H Ω, M v =ᵐ[μ Ω] (fun x => a x * v x)) : mult Ω a = M := by
  have hex : ∃ L : H Ω →L[ℝ] H Ω, ∀ v : H Ω, L v =ᵐ[μ Ω] (fun x => a x * v x) :=
    ⟨M,h⟩
  unfold mult
  rw [dite_eq_left hex]
  ext1 v
  exact Lp.ext ((hex.choose_spec v).trans (h v).symm)

theorem mult_ae (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (ha : Continuous a) (v : H Ω) : mult Ω a v =ᵐ[μ Ω] (fun x => a x * v x) := by
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn
  have hm : MemLp a ⊤ (μ Ω) := by
    apply memLp_top_of_bound ha.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using hC x (subset_closure hx)
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL (μ Ω) ⊤ 2 2 (hm.toLp a)
  have hM (g : H Ω) : M g =ᵐ[μ Ω] (fun x => a x * g x) := by
    refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hm.toLp a) g).trans ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    exact congrArg (fun y => y * g x) hx
  rw [mult_eq hM]
  exact hM v

theorem mult_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} {A : E → Space d → ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hP : IsOpen P)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry A) (P ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p => mult Ω (A p)) P := by
  obtain ⟨M,hM,he⟩ := smooth_multiplier ho hb hP ha
  exact hM.congr (fun p hp => mult_eq (he p hp))

theorem mult_one (Ω : Set (Space d)) : mult Ω (fun _ => 1) = ContinuousLinearMap.id ℝ _ := by
  apply mult_eq
  intro v
  simp

theorem mult_symmetric (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (ha : Continuous a) (u v : H Ω) : ⟪mult Ω a u,v⟫ = ⟪u,mult Ω a v⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mult_ae ho hb ha u, mult_ae ho hb ha v] with x hu hv
  rw [hu, hv, Real.inner_apply, Real.inner_apply]
  ring

def multTest (ha : ContDiff ℝ ∞ a) (η : Test Ω) : Test Ω where
  f := a * η.f
  smooth := ha.mul η.smooth
  compact := η.compact.mul_left
  inside := tsupport_mul_subset_right.trans η.inside

theorem multTest_val (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (ha : ContDiff ℝ ∞ a) (η : Test Ω) :
    (multTest ha η).val = mult Ω a η.val := by
  apply Lp.ext
  refine (multTest ha η).val_ae.trans <| EventuallyEq.trans ?_
    (mult_ae ho hb ha.continuous η.val).symm
  filter_upwards [η.val_ae] with x hx
  exact congrArg (a x * ·) hx.symm

end Kirchhoff.Weights.Domains.BoundaryJet
