module

public import Damping.Statement
public import Damping.GlobalGraphSpace
public import Damping.LocalStrong

@[expose] public section

/-!
# Recovering Hilbert curves from a spectral solution

The initial values and the strong derivative of the displacement are
identities in H. Continuity in the graph domains is given by four
continuous H-valued maps. The scalar equations keep a common exceptional
set in the nonlinear evolution.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping
open Local.Graph

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
    {J : Set ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

/-- Continuity of the fractional powers as L² curves. -/
theorem Local.IsSolution.graph_powers
    (hs : Local.IsSolution ν ω g m J 0 u₀ v₀ u v) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) :
    ∃ X V : ℝ → Lp E 2 ν, ContinuousOn X J ∧ ContinuousOn V J ∧
      ∀ t ∈ J, (⇑(X t) =ᵐ[ν] fun y => Local.Graph.factor (3/4) (ω y) (u t y)) ∧
        (⇑(V t) =ᵐ[ν] fun y => Local.Graph.factor (1/4) (ω y) (v t y)) := by
  obtain ⟨X, hX, hcX⟩ := hs.continuous_observation hω hmω
      (fun y x _ => factor (3/4) (ω y) x)
      (fun t ht => factor_meas hmω (hs.domain t ht).measU _)
      (fun _ _ _ _ _ => (smul_sub _ _ _).symm)
      (K := 1) (fun y x z => by rw [one_mul]; exact (below (hω y) x z).2.2.1)
  obtain ⟨V, hV, hcV⟩ := hs.continuous_observation hω hmω
      (fun y _ z => factor (1/4) (ω y) z)
      (fun t ht => factor_meas hmω (hs.domain t ht).measV _)
      (fun _ _ _ _ _ => (smul_sub _ _ _).symm)
      (K := 1) (fun y x z => by rw [one_mul]; exact (below (hω y) x z).2.2.2)
  exact ⟨X, V, hcX, hcV, fun t ht => ⟨hX t ht, hV t ht⟩⟩

namespace Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {A : H →ₗ.[𝕜] H} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {p q : H} {P Q : ℝ → H}

/-- An H-valued spectral solution with genuine graph continuity.
Time differentiation uses the canonical restriction of scalars. -/
structure Evolution (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω g : Y → ℝ) (m : ℝ → ℝ) (J : Set ℝ)
    (p q : H) (P Q : ℝ → H) : Prop where
  initial : P 0 = p ∧ Q 0 = q
  cont : ContinuousOn P J ∧ ContinuousOn Q J
  derivative : letI : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
               ∀ t ∈ J, HasDerivWithinAt P (Q t) J t
  graphs : ∃ X V : ℝ → H, ContinuousOn X J ∧ ContinuousOn V J ∧
    ∀ t ∈ J, Multiplies U (fun y => ω y ^ (2 * (3/4 : ℝ))) (P t) (X t) ∧
      Multiplies U (fun y => ω y ^ (2 * (1/4 : ℝ))) (Q t) (V t)
  modal : ∃ f h : ℝ → Y → 𝕜, Local.IsSolution ν ω g m J 0 (U p) (U q) f h ∧
    ∀ t ∈ J, ⇑(U (P t)) =ᵐ[ν] f t ∧ ⇑(U (Q t)) =ᵐ[ν] h t

theorem Evolution.domain (hs : Evolution U ω g m J p q P Q)
    {t : ℝ} (ht : t ∈ J) : InPower U ω (3/4) (P t) ∧ InPower U ω (1/4) (Q t) := by
  obtain ⟨X,V,_,_,h⟩ := hs.graphs
  exact ⟨⟨X t,(h _ ht).1⟩,⟨V t,(h _ ht).2⟩⟩

/-- Transfer the spectral solution to H using the same representatives. -/
theorem Represents.lift (hA : Represents A U ω)
    {f h : ℝ → Y → 𝕜} (hs : Local.IsSolution ν ω g m J 0 (U p) (U q) f h)
    (hJ : J.OrdConnected) :
    ∃ P Q : ℝ → H, Evolution U ω g m J p q P Q ∧
      ∀ t ∈ J, ⇑(U (P t)) =ᵐ[ν] f t ∧ ⇑(U (Q t)) =ᵐ[ν] h t := by
  obtain ⟨F,G,hFG,hF,hG,hFG'⟩ := hs.displacement_derivative hJ hA.2.1 hA.1
  obtain ⟨X,V,hX,hV,hXV⟩ := hs.graph_powers hA.1 hA.2.1
  let P := U.symm ∘ F
  let Q := U.symm ∘ G
  have coord (t : ℝ) (ht : t ∈ J) : ⇑(U (P t)) =ᵐ[ν] f t ∧ ⇑(U (Q t)) =ᵐ[ν] h t := by
    simpa only [P, Q, Function.comp_apply, U.apply_symm_apply] using hFG t ht
  refine ⟨P, Q, ⟨?_, ⟨U.symm.continuous.comp_continuousOn hF,
    U.symm.continuous.comp_continuousOn hG⟩, ?_, ?_, ⟨f, h, hs, coord⟩⟩, coord⟩
  · have h0 := coord 0 hs.start
    refine ⟨U.injective (Lp.ext (h0.1.trans ?_)), U.injective (Lp.ext (h0.2.trans ?_))⟩
    · exact hs.modes.mono fun _ hy => hy.initialU
    · exact hs.modes.mono fun _ hy => hy.initialV
  · let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
    have := IsScalarTower.restrictScalars ℝ 𝕜 H
    let L := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    intro t ht
    exact L.hasFDerivAt.comp_hasDerivWithinAt t (hFG' t ht)
  · refine ⟨U.symm ∘ X, U.symm ∘ V, U.symm.continuous.comp_continuousOn hX,
      U.symm.continuous.comp_continuousOn hV, ?_⟩
    intro t ht
    simp only [Multiplies, Function.comp_apply, U.apply_symm_apply]
    have h0 := coord t ht
    have h1 := hXV t ht
    constructor
    · filter_upwards [h0.1, h1.1] with y hy hy'
      rw [hy]
      exact hy'
    · filter_upwards [h0.2, h1.2] with y hy hy'
      rw [hy]
      exact hy'

/-- Existence and uniqueness on the common forward part of every time
interval of a competing spectral solution. -/
def Solvable (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω g : Y → ℝ) (m : ℝ → ℝ) (p q : H) : Prop :=
  ∃ P Q, Evolution U ω g m (Ici 0) p q P Q ∧
    ∀ J : Set ℝ, J.OrdConnected → ∀ R S, Evolution U ω g m J p q R S →
      ∀ t ∈ J, 0 ≤ t → P t = R t ∧ Q t = S t

theorem Represents.lift_unique (hA : Represents A U ω)
    (hs : GloballySolvable ν ω g m (U p) (U q)) :
    Solvable U ω g m p q := by
  obtain ⟨f,h,hsol,hu⟩ := hs
  obtain ⟨P,Q,hPQ,h0⟩ := hA.lift hsol ordConnected_Ici
  refine ⟨P,Q,hPQ,?_⟩
  intro J hJ R S hRS t ht ht₀
  obtain ⟨w,z,hsol',h1⟩ := hRS.modal
  have h2 := hu J hJ w z hsol'
  obtain ⟨hP,hQ⟩ := h0 t ht₀
  obtain ⟨hR,hS⟩ := h1 t ht
  refine ⟨U.injective (Lp.ext ?_), U.injective (Lp.ext ?_)⟩
  · filter_upwards [hP,hR,h2] with y hP' hR' h2'
    exact hP'.trans ((h2' t ht ht₀).1.trans hR'.symm)
  · filter_upwards [hQ,hS,h2] with y hQ' hS' h2'
    exact hQ'.trans ((h2' t ht ht₀).2.trans hS'.symm)

theorem inPower_of_coordinates {x : H} {f : Y → 𝕜} {s : ℝ}
    (h : ⇑(U x) =ᵐ[ν] f) (hf : MemLp (fun y => (ω y ^ (2*s)) • f y) 2 ν) :
    InPower U ω s x := by
  apply inPower_iff_memLp.mpr
  refine MemLp.ae_eq ?_ hf
  filter_upwards [h] with y hy
  rw [hy]

end Spectral
end Damping
