module

public import Damping.LocalAcceleration

@[expose] public section

/-!
# Graph-space equations in spectral coordinates

The displacement equation is imposed as a norm derivative in L². The
velocity equation uses the multiplier (1+ω)^(-1/2), giving differentiation
in the dual of the velocity graph space. Values of any trajectories are
specified only almost everywhere separately for each time.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y]

def acc (ω g c : ℝ) (x z : E) : E :=
  (-(ω * c)) • (ω • x) - (2 * g) • z

def Motion (ν : Measure Y) (ω g : Y → ℝ) (c : ℝ → ℝ)
    (J : Set ℝ) (u v : ℝ → Y → E) : Prop :=
  ∃ U D V A : ℝ → Lp E 2 ν, ∀ t ∈ J,
    HasDerivWithinAt U (D t) J t ∧ HasDerivWithinAt V (A t) J t ∧
    ⇑(U t) =ᵐ[ν] u t ∧ ⇑(D t) =ᵐ[ν] v t ∧
    ⇑(V t) =ᵐ[ν] (fun y => minusQuarter (ω y) • v t y) ∧
    ⇑(A t) =ᵐ[ν] (fun y => minusQuarter (ω y) • acc (ω y) (g y) (c t) (u t y) (v t y))

variable {ν μ : Measure Y} {ω g : Y → ℝ} {c m : ℝ → ℝ}
  {J I : Set ℝ} {a : ℝ} {u₀ v₀ : Y → E} {u v w z : ℝ → Y → E}

theorem IsSolution.motion (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) {G : ℝ} (hgrowth : ∀ y, g y ≤ G * (1 + ω y))
    (hm : ContinuousOn m (Ici 0)) :
    Motion ν ω g (fun t => m (strain ν ω (u t))) J u v := by
  obtain ⟨U, D, hUD, _, _, hU⟩ := h.displacement_derivative hJ hω hmω
  obtain ⟨V, A, _, _, hVA⟩ := h.velocity_derivative hJ hω hmω hg hmg hgrowth hm
  exact ⟨U, D, V, A, fun t ht =>
    ⟨hU t ht, (hVA t ht).2.2, (hUD t ht).1, (hUD t ht).2, (hVA t ht).1, (hVA t ht).2.1⟩⟩

namespace Motion

/-- Restriction in spectrum and time preserves both derivative equations. -/
theorem restrict (h : Motion ν ω g c J u v) (hμ : μ ≤ ν) (hI : I ⊆ J) :
    Motion μ ω g c I u v := by
  obtain ⟨U, D, V, A, H⟩ := h
  have hμ₁ : μ ≤ (1 : ℝ≥0∞) • ν := by simpa only [one_smul] using hμ
  let L : Lp E 2 ν →L[ℝ] Lp E 2 μ := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ₁
  have hL {f : Lp E 2 ν} {w : Y → E} (hf : ⇑f =ᵐ[ν] w) : ⇑(L f) =ᵐ[μ] w :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ₁ f).trans
      (hf.filter_mono (ae_mono hμ))
  refine ⟨L ∘ U, L ∘ D, L ∘ V, L ∘ A, fun t ht => ?_⟩
  obtain ⟨hu, hv, hU, hD, hV, hA⟩ := H t (hI ht)
  exact ⟨L.hasFDerivAt.comp_hasDerivWithinAt t (hu.mono hI),
    L.hasFDerivAt.comp_hasDerivWithinAt t (hv.mono hI), hL hU, hL hD, hL hV, hL hA⟩

/-- At fixed coefficient the graph-space evolution is linear. -/
theorem sub (h : Motion ν ω g c J u v) (h' : Motion ν ω g c J w z) :
    Motion ν ω g c J (u - w) (v - z) := by
  obtain ⟨U, D, V, A, H⟩ := h
  obtain ⟨U', D', V', A', H'⟩ := h'
  refine ⟨U - U', D - D', V - V', A - A', fun t ht => ?_⟩
  obtain ⟨hu, hv, hU, hD, hV, hA⟩ := H t ht
  obtain ⟨hu', hv', hU', hD', hV', hA'⟩ := H' t ht
  refine ⟨hu.sub hu', hv.sub hv', (Lp.coeFn_sub _ _).trans (hU.sub hU'),
    (Lp.coeFn_sub _ _).trans (hD.sub hD'), ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (V t) (V' t), hV, hV'] with y hy h1 h2
    simp only [Pi.sub_apply, hy, h1, h2, smul_sub]
  · filter_upwards [Lp.coeFn_sub (A t) (A' t), hA, hA'] with y hy h1 h2
    simp only [Pi.sub_apply, hy, h1, h2, acc, smul_sub]
    exact sub_sub_sub_comm _ _ _ _

end Motion
end Damping.Local
