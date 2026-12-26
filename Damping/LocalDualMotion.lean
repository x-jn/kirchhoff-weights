module

public import Damping.LocalDual
public import Damping.LocalConverse

@[expose] public section

/-!
# The velocity equation as a strong derivative in the continuous dual

The graph and dual coordinate identifications are exact isometries.
The displacement equation retains all zero-frequency data. The velocity
equation takes values in the actual continuous dual of the velocity graph.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {c m : ℝ → ℝ}
  {J : Set ℝ} {a : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

namespace Quarter

def riesz : Lp E 2 ν ≃L[ℝ] StrongDual ℝ (Lp E 2 ν) :=
  (InnerProductSpace.toDual ℝ _).toContinuousLinearEquiv

theorem dual_riesz {f : Y → E} {F : Lp E 2 ν}
    (hF : ⇑F =ᵐ[ν] (fun y => minusQuarter (ω y) • f y)) :
    Dual ω f (riesz F) := by
  change ⇑((InnerProductSpace.toDual ℝ _).symm (InnerProductSpace.toDual ℝ _ F)) =ᵐ[ν] _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact hF

end Quarter

/-- The within-set derivative using the norm topology of the target.
Bundling the normed-space instance here keeps the derivative on a space
of functionals definitionally aligned with the chain rule. -/
abbrev NormDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : ℝ → F) (A : F) (I : Set ℝ) (r : ℝ) : Prop :=
  HasDerivWithinAt V A I r

private theorem transfer {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (R : F ≃L[ℝ] X) {V : ℝ → F} {A : F}
    {t : ℝ} (h : NormDerivative V A J t) :
    NormDerivative (R ∘ V) (R A) J t :=
  R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h

/-- The velocity equation in the dual norm is exactly the motion
equation in reciprocal square-root coordinates. -/
theorem motion_iff_dual :
    Motion ν ω g c J u v ↔
    ∃ U D : ℝ → Lp E 2 ν, ∃ V A : ℝ → StrongDual ℝ (Lp E 2 ν), ∀ t ∈ J,
      HasDerivWithinAt U (D t) J t ∧ NormDerivative V (A t) J t ∧
      ⇑(U t) =ᵐ[ν] u t ∧ ⇑(D t) =ᵐ[ν] v t ∧
      Quarter.Dual ω (v t) (V t) ∧
      Quarter.Dual ω (fun y => acc (ω y) (g y) (c t) (u t y) (v t y)) (A t) := by
  constructor
  · rintro ⟨U, D, V, A, H⟩
    let R := Quarter.riesz (ν := ν) (E := E)
    refine ⟨U, D, R ∘ V, R ∘ A, fun t ht => ?_⟩
    obtain ⟨hu, hv, hU, hD, hV, hA⟩ := H t ht
    have hfd := transfer (F := Lp E 2 ν) (X := StrongDual ℝ (Lp E 2 ν)) R hv
    exact ⟨hu, hfd, hU, hD,
      Quarter.dual_riesz (ω := ω) (F := V t) (f := v t) hV,
      Quarter.dual_riesz (ω := ω) (F := A t) hA⟩
  · rintro ⟨U, D, V, A, H⟩
    let S := (Quarter.riesz (ν := ν) (E := E)).symm
    refine ⟨U, D, S ∘ V, S ∘ A, fun t ht => ?_⟩
    obtain ⟨hu, hv, hU, hD, hV, hA⟩ := H t ht
    have hfd := transfer (X := Lp E 2 ν) (F := StrongDual ℝ (Lp E 2 ν)) S hv
    exact ⟨hu, hfd, hU, hD, hV, hA⟩

/-- At most linear damping makes both the velocity and its dual
derivative continuous as curves of bounded functionals. -/
theorem IsSolution.dual_derivative (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) {G : ℝ} (hgrowth : ∀ y, g y ≤ G * (1 + ω y))
    (hm : ContinuousOn m (Ici 0)) :
    ∃ V A : ℝ → StrongDual ℝ (Lp E 2 ν), ContinuousOn V J ∧ ContinuousOn A J ∧
      ∀ t ∈ J, Quarter.Dual ω (v t) (V t) ∧
        Quarter.Dual ω (fun y => acc (ω y) (g y) (m (strain ν ω (u t))) (u t y) (v t y)) (A t) ∧
        NormDerivative V (A t) J t := by
  obtain ⟨V, A, hcV, hcA, H⟩ := h.velocity_derivative hJ hω hmω hg hmg hgrowth hm
  let R := Quarter.riesz (ν := ν) (E := E)
  refine ⟨R ∘ V, R ∘ A, R.continuous.comp_continuousOn hcV,
    R.continuous.comp_continuousOn hcA, fun t ht => ?_⟩
  obtain ⟨hV, hA, hd⟩ := H t ht
  have hfd := transfer (F := Lp E 2 ν) (X := StrongDual ℝ (Lp E 2 ν)) R hd
  exact ⟨Quarter.dual_riesz (ω := ω) (F := V t) (f := v t) hV,
    Quarter.dual_riesz (ω := ω) (F := A t) hA, hfd⟩

end Damping.Local
