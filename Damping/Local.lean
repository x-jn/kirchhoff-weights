module

public import Damping.LocalRegular
public import Damping.LocalCoefficient
public import Damping.LocalLifespan
public import Damping.GlueDefs

@[expose] public section

/-!
# Uniform local existence for the damped spectral equation

We solve the coefficient problem by contraction. The lifespan is independent
of the spectral measure, the initial time, the damping multiplier and the
undifferentiated component of the initial displacement.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal Topology

namespace Damping.Local

/-- The local time can be chosen before the spectrum, the initial time,
the fibres, the damping coefficient, and the Cauchy data. -/
theorem uniform_interval.{y,e} {m : ℝ → ℝ} {μ B : ℝ}
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (hB : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (Y : Type y) [MeasurableSpace Y] (ν : Measure Y) (E : Type e)
        [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (ω g : Y → ℝ), Measurable ω → Measurable g → (∀ y, 0 ≤ ω y) → (∀ y, 0 ≤ g y) →
        ∀ (a : ℝ) (u₀ v₀ : Y → E), InDomain ν ω u₀ v₀ →
          (∫ y, density (ω y) (u₀ y) (v₀ y) ∂ν) ≤ B →
            ∃ u v, IsSolution ν ω g m (Icc a (a + δ)) a u₀ v₀ u v := by
  obtain ⟨K, L, k, r, δ, hK, hKμ, hKexp, hKinit, hL, hk, hr, hbudget, hδ, hrδ, hshort, hslow⟩ :=
    local_parameters hm hμ hB
  refine ⟨δ, hδ, ?_⟩
  intro Y _ ν E _ _ _ ω g hmω hmg hω hg a u₀ v₀ h₀ hdata
  let b := a + δ
  have hab : a ≤ b := le_add_of_nonneg_right hδ.le
  have hb : b - a = δ := add_sub_cancel_left _ _
  let c₀ := m (strain ν ω u₀)
  have hi := LinearFamily.strain_range h₀ hmω hω hdata
  have hμ₀ : μ ≤ c₀ := hmμ _ hi.1
  have hK₀ : c₀ ≤ K := hKinit _ hi
  let A := Coefficient.Admissible a b μ c₀ k
  have ctrl (c : ℝ → ℝ) (hc : A c) : Controlled a b μ K k c :=
    ⟨hμ, hK, hKμ, hKexp, hc.start.trans_le hK₀, hc.lower, hc.lip,
      hb.trans_le hshort, by rw [hb]; exact hslow⟩
  have lin (c : ℝ → ℝ) (hc : A c) :
      ∃ u v, LinearFamily ν ω g a b c u₀ v₀ u v :=
    LinearFamily.exists_family hab hc.lip.continuousOn hmω hmg h₀
  choose U V hUV using lin
  let Ψ := fun c hc t => m (strain ν ω (U c hc t))
  have hS (c : ℝ → ℝ) (hc : A c) (t : ℝ) (ht : t ∈ Icc a b) :
      strain ν ω (U c hc t) ∈ Icc 0 (K ^ 3 * B) :=
    (hUV c hc).strain_control (ctrl c hc) h₀ hmω hω hg hdata ht
  have hself (c : ℝ → ℝ) (hc : A c) : A (Ψ c hc) := by
    refine ⟨?_, fun s hs => hmμ _ (hS c hc s hs).1, LipschitzOnWith.of_dist_le_mul ?_⟩
    · have he : U c hc a = u₀ := funext fun y => ((hUV c hc).modes y).initialU
      exact congrArg (fun q => m (strain ν ω q)) he
    · intro s hs t ht
      have hinc := (hUV c hc).strain_lip (ctrl c hc) h₀ hmω hω hg hdata hs ht
      apply (hL.dist_le_mul _ (hS c hc s hs) _ (hS c hc t ht)).trans
      rw [Real.dist_eq, Real.dist_eq, hk]
      exact (mul_le_mul_of_nonneg_left hinc (show 0 ≤ (L : ℝ) from L.2)).trans_eq (by ring!)
  have hcontract (c : ℝ → ℝ) (hc : A c) (d : ℝ → ℝ) (hd : A d)
      (D : ℝ) (hD : 0 ≤ D) (hcd : ∀ s ∈ Icc a b, |c s - d s| ≤ D)
      (t : ℝ) (ht : t ∈ Icc a b) :
      |Ψ c hc t - Ψ d hd t| ≤ D / 2 := by
    have hdiff := (hUV c hc).strain_stability (hUV d hd) (ctrl c hc) (ctrl d hd)
      h₀ hmω hω hg hdata hr (hb.trans_le hrδ) hD hcd ht
    rw [← Real.dist_eq]
    apply (hL.dist_le_mul _ (hS c hc t ht) _ (hS d hd t ht)).trans
    rw [Real.dist_eq]
    apply (mul_le_mul_of_nonneg_left hdiff (show 0 ≤ (L : ℝ) from L.2)).trans
    linarith! only [mul_le_mul_of_nonneg_right hbudget hD]
  obtain ⟨c, hc, hfixed⟩ := Coefficient.fixed hab hμ₀ Ψ hself hcontract
  have h := hUV c hc
  refine ⟨U c hc, V c hc, ⟨le_rfl, hab⟩, fun _ ht => h.domain (ctrl c hc) h₀ hmω hω hg ht,
    fun _ ht => h.graph_continuous (ctrl c hc) h₀ hmω hω hg ht,
    Eventually.of_forall fun y => ?_⟩
  have hy := h.modes y
  refine ⟨hy.initialU, hy.initialV, hy.du, ?_⟩
  intro t ht
  have hv := hy.dv t ht
  rw [hfixed ht] at hv
  exact hv

/-- Uniform existence in D for all nonnegative measurable friction multipliers.
The linear growth restriction on friction is not needed for the fixed point. -/
theorem uniformLocal.{y,e} {Y : Type y} [MeasurableSpace Y] (ν : Measure Y) (E : Type e) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ω g : Y → ℝ} {m : ℝ → ℝ} {μ : ℝ}
    (hmω : Measurable ω) (hmg : Measurable g) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x) :
    UniformLocal ν ω g m E := by
  intro B hB
  obtain ⟨δ, hδ, h⟩ := uniform_interval.{y,e} hm hμ hmμ hB
  exact ⟨δ, hδ, h Y ν E ω g hmω hmg hω hg⟩

end Damping.Local
