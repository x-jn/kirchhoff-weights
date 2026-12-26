module

public import Damping.Statement
public import Damping.UniquenessScale
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Changing the time scale in graph regularity

The order criterion for the damping survives reduction by a constant
factor. Independently, every smooth operator-power curve can be
transported to a new time scale with an arbitrary constant amplitude.
-/

noncomputable section
namespace Damping
open Set MeasureTheory
open scoped ContDiff

theorem RegularDamping.reduce {γ : ℝ → ℝ} (hγ : RegularDamping γ)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) :
    RegularDamping (fun x => k * γ x) := by
  obtain ⟨hm,hp,θ,hθ,hr⟩ := hγ
  refine ⟨fun x hx y hy h => mul_le_mul_of_nonneg_left (hm hx hy h) hk,
    fun x hx => mul_nonneg hk (hp x hx), θ, hθ, ?_⟩
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have h1 := hp _ hx0
  have h2 := hp _ hy0
  have hu := (div_le_div_iff₀ (by positivity : 0 < 1 + γ x)
    (by positivity : 0 < 1 + γ y)).mp (hr hx hy hxy)
  have hv : x ^ θ ≤ y ^ θ := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + γ x)
    exact (mul_le_mul_of_nonneg_left (add_le_add_right (hm hx0 hy0 hxy) _)
      (Real.rpow_nonneg hx0 θ)).trans hu
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hu hk,
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hk')]

namespace Spectral
variable {H Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ}
  {J : Set ℝ} {P : ℝ → H} {b T : ℝ}

/-- A common H-valued trajectory smooth in every graph norm. Both
components of each graph have their own actual H-valued curves. -/
def SmoothPowers (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ)
    (J : Set ℝ) (P : ℝ → H) : Prop :=
  ContDiffOn ℝ ∞ P J ∧ ∀ q : ℝ, 0 ≤ q → ∃ X : ℝ → H,
    ContDiffOn ℝ ∞ X J ∧ ∀ t ∈ J, Multiplies U (fun y => ξ y ^ (2*q)) (P t) (X t)

theorem SmoothPowers.domain (h : SmoothPowers U ξ J P) {q t : ℝ} (hq : 0 ≤ q)
    (ht : t ∈ J) : InPower U ξ q (P t) := by
  obtain ⟨X,-,hX⟩ := h.2 q hq
  exact ⟨X t,hX _ ht⟩

theorem SmoothPowers.rescale (h : SmoothPowers U ξ (Ico 0 T) P) (hb : 0 < b) (k : ℝ) :
    SmoothPowers U ξ (Ico 0 (b * T)) (fun t => k • P (t / b)) := by
  have htime : MapsTo (fun t => t / b) (Ico (0 : ℝ) (b*T)) (Ico 0 T) :=
    fun _ ht => SpectralTail.scaled_time_mem hb ht
  have hs {f : ℝ → H} (hf : ContDiffOn ℝ ∞ f (Ico 0 T)) :
      ContDiffOn ℝ ∞ (fun t => k • f (t / b)) (Ico 0 (b*T)) :=
    contDiffOn_const.smul (hf.comp (contDiffOn_id.div_const b) htime)
  refine ⟨hs h.1,?_⟩
  intro q hq
  obtain ⟨X,hX,hg⟩ := h.2 q hq
  exact ⟨fun t => k • X (t / b),hs hX,fun _ ht =>
    SpectralTail.scale_multiplier (hg _ (htime ht)) k⟩

end Spectral
end Damping
