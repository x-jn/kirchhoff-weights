module

public import Damping.Dini
public import Damping.SpectralPhysical
public import Damping.UniquenessWindows
public import Damping.UniquenessEvolution
public import Damping.UniquenessRetention

@[expose] public section

/-!
# Physical blow-up from a normalized trajectory on disjoint windows

The input law is the affine law of the normalized construction. The
output law is 1+s. The actual loss is controlled up to the endpoint
and the same solution has all the stated divergence properties.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Clusters Damping.Spectral Damping.Energy Damping.Local

variable {H Y ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H} {S : Windows ι F ω}
  {γ c : ℝ → ℝ} {β T E δ : ℝ} {τ p : ℕ → ℝ} {x z : ℝ → S.Profile}

/-- The input x is the scaled displacement, so division by the positive
window frequency is performed before applying the unitary map. -/
def physicalU (S : Windows ι F ω) (β : ℝ) (x : ℝ → S.Profile) (t : ℝ) : H :=
  (Real.sqrt β)⁻¹ • S.total (S.unweight (x (t / Real.sqrt β)))

def physicalV (S : Windows ι F ω) (β : ℝ) (z : ℝ → S.Profile) (t : ℝ) : H :=
  β⁻¹ • S.total (z (t / Real.sqrt β))

def physicalPower (S : Windows ι F ω) (β : ℝ) (γ : ℝ → ℝ)
    (z : ℝ → S.Profile) (t : ℝ) : ℝ :=
  ∫ y, γ (ω y) * ‖β⁻¹ • S.coord (z (t / Real.sqrt β)) y‖ ^ 2 ∂ν

variable [CompleteSpace H] [Countable ι]

theorem physical_windows (hA : Represents A F ω)
    (hγ : Damping.RegularDamping γ)
    (hx : S.Rapid (Ico 0 T) x) (hz : S.Rapid (Ico 0 T) z)
    (hmot : S.PairMotion (Ico 0 T) (fun r => Real.sqrt β * γ r) c x z)
    (hc : EqOn c (fun t => β + ‖S.total (x t)‖ ^ 2) (Ico 0 T))
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hdiv : Tendsto p atTop atTop)
    (hβ : 0 < β) (hE : 0 < E) (hδ : δ ≤ E / 2)
    (hinit : total ν ω (fun r => β+r) (S.coord (S.unweight (x 0))) (S.coord (z 0)) = E)
    (hret : ∀ t ∈ Ico 0 T, E - δ ≤
      total ν ω (fun r => β+r) (S.coord (S.unweight (x t))) (S.coord (z t)))
    {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i) (hs : Summable ε)
    (hsmall : (∑' i, ε i) ≤ retained E β / 2)
    (hpass : ∀ j, ∀ t ∈ Ico (τ j) (τ (j+1)), ∀ i,
      p j ≤ S.lo i ∨ ‖x t i‖ ^ 2 + ‖z t i‖ ^ 2 ≤ ε i) :
    let T' := Real.sqrt β * T
    let U := physicalU S β x
    let V := physicalV S β z
    let D := physicalPower S β γ z
    Evolution F ω (γ ∘ ω) (fun r => 1+r) (Ico 0 T') (U 0) (V 0) U V ∧
    OperatorBlowup F ω T' U V ∧
    IntegrableOn D (Ico 0 T') ∧ 4 * (∫ r in Ico 0 T', D r) ≤ δ / β ^ 2 ∧
    ∀ J : Set ℝ, J.OrdConnected → T' ∈ J →
      ¬ ∃ W R, Evolution F ω (γ ∘ ω) (fun r => 1+r) J (U 0) (V 0) W R := by
  have hT : 0 < T := h₀ ▸ hτ.gt_of_tendsto hlim 0
  have hb := Real.sqrt_pos.mpr hβ
  have hgm : Monotone (fun r : Ici (0 : ℝ) => γ r) :=
    fun a b hab => hγ.1 a.property b.property hab
  have hmg : Measurable (γ ∘ ω) :=
    hgm.measurable.comp (show Measurable (fun y => (⟨ω y, hA.2.1 y⟩ : Ici (0 : ℝ))) from
      hA.1.subtype_mk)
  have hγ₀ := hγ.2.1
  obtain ⟨hm, _, θ, hθ, hquot⟩ := hγ
  have hG := add_nonneg zero_le_one (hγ₀ 1 zero_le_one)
  have hgG := Damping.Dini.damping_linear_bound hm hγ₀ hθ hquot
  have hs' := hmot.kirchhoff (m := fun r => β+r) hc
  have hsol := hs'.isSolution (m := fun r => β+r) (left_mem_Ico.mpr hT) hA.2.1
    hx.unweight hz (fun _ _ => rfl)
  have hgG' (y : Y) : Real.sqrt β * γ (ω y) ≤
      Real.sqrt β * (1 + γ 1) * (1 + ω y) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgG _ (hA.2.1 y)) hb.le
  have hloss := (loss_of_retention hsol hA.1 hA.2.1 (measurable_const.mul hmg)
    (fun y => mul_nonneg hb.le (hγ₀ _ (hA.2.1 y))) (mul_nonneg hb.le hG) hgG'
    hβ hinit hret).1
  have hpass' (j : ℕ) (t : ℝ) (ht : t ∈ Ico (τ j) (τ (j+1))) (i : ι) :
      p j ≤ S.lo i ∨ ‖S.weighted (1/2) (S.unweight (x t)) i‖ ^ 2 + ‖z t i‖ ^ 2 ≤ ε i := by
    rw [S.weighted_half_unweight]
    exact hpass j t ht i
  obtain ⟨hphys,hUV,hbl,_,hno⟩ := normalized_windows hA hx.unweight hz hs'
    hτ h₀ hlim hdiv hmg hγ₀ hG hgG hβ hE hinit (fun t ht => (hloss t ht).trans hδ)
    hε hs hsmall hpass'
  obtain ⟨_,hi,hD,_⟩ := physical_retention (g := γ ∘ ω) hsol hA.1 hA.2.1
    hmg (fun y => hγ₀ _ (hA.2.1 y)) hG (fun y => hgG _ (hA.2.1 y)) hβ hinit hret
  refine ⟨evolution_of_coordinates hA hphys hUV ordConnected_Ico,hbl,hi,hD,?_⟩
  rintro J hJ hT' ⟨W,R,hWR⟩
  obtain ⟨u,v,huv,_⟩ := hWR.modal
  have hi₀ := hUV 0 hphys.start
  exact hno J hJ hT' _ _ (hi₀.mono fun _ hy => hy.1.symm)
    (hi₀.mono fun _ hy => hy.2.symm) ⟨u,v,huv⟩

end Damping.SpectralTail
