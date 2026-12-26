module

public import Damping.UniquenessApplication
public import Damping.SpectralEvolution

@[expose] public section

/-!
# Applying the terminal estimates to rapidly converging windows

This reduction starts with the normalized spectral trajectory assembled
from profiles. Power membership, the graph representatives and all
packet sums in the terminal argument are consequences of rapid convergence.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Spectral Damping.Clusters Damping.Local

variable {H Y ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [Countable ι] [MeasurableSpace Y]
  {ν : Measure Y} {ω : Y → ℝ} {γ : ℝ → ℝ} {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H}
  {T E β G : ℝ} {τ p : ℕ → ℝ}

theorem normalized_windows (hA : Represents A F ω) {S : Windows ι F ω}
    {f z : ℝ → S.Profile}
    (hf : S.Rapid (Ico 0 T) f) (hz : S.Rapid (Ico 0 T) z)
    (hsol : S.Solves (Ico 0 T) (fun r => Real.sqrt β * γ r)
      (fun t => β + ‖S.powerTotal (1/2) (f t)‖ ^ 2) f z)
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hdiv : Tendsto p atTop atTop)
    (hg : Measurable (γ ∘ ω)) (hg₀ : ∀ r ≥ 0, 0 ≤ γ r)
    (hG : 0 ≤ G) (hgG : ∀ r ≥ 0, γ r ≤ G * (1 + r))
    (hβ : 0 < β) (hE : 0 < E)
    (hinit : Energy.total ν ω (fun s => β + s) (S.coord (f 0)) (S.coord (z 0)) = E)
    (hloss : ∀ t ∈ Ico 0 T, 4 * (∫ r in (0 : ℝ)..t,
      ∫ y, (Real.sqrt β * γ (ω y)) * ‖S.coord (z r) y‖ ^ 2 ∂ν) ≤ E / 2)
    {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i) (hs : Summable ε) (hsmall : ∑' i, ε i ≤ retained E β / 2)
    (hpass : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)), ∀ i, p j ≤ S.lo i ∨
      ‖S.weighted (1/2) (f t) i‖ ^ 2 + ‖z t i‖ ^ 2 ≤ ε i) :
    let c := Real.sqrt β
    let T' := c * T
    let u' := fun t y => c⁻¹ • S.coord (f (t / c)) y
    let v' := fun t y => β⁻¹ • S.coord (z (t / c)) y
    let U' := fun t => c⁻¹ • S.total (f (t / c))
    let V' := fun t => β⁻¹ • S.total (z (t / c))
    IsSolution ν ω (γ ∘ ω) (fun s => 1 + s) (Ico 0 T') 0 (u' 0) (v' 0) u' v' ∧
    (∀ t ∈ Ico 0 T', ∀ᵐ y ∂ν, F (U' t) y = u' t y ∧ F (V' t) y = v' t y) ∧
    OperatorBlowup F ω T' U' V' ∧ Escapes ν ω T' (fun t y => ω y • u' t y) v' ∧
    ∀ J : Set ℝ, J.OrdConnected → T' ∈ J → ∀ p₀ q₀,
      u' 0 =ᵐ[ν] p₀ → v' 0 =ᵐ[ν] q₀ →
      ¬ ∃ w y, IsSolution ν ω (γ ∘ ω) (fun s => 1 + s) J 0 p₀ q₀ w y := by
  have hT : 0 < T := h₀ ▸ hτ.gt_of_tendsto hlim 0
  have hfull : IsSolution ν ω (fun y => Real.sqrt β * γ (ω y)) (fun s => β + s)
      (Ico 0 T) 0 (S.coord (f 0)) (S.coord (z 0))
      (fun t => S.coord (f t)) (fun t => S.coord (z t)) :=
    hsol.isSolution (m := fun s => β + s) (left_mem_Ico.mpr hT) hA.2.1 hf hz (fun _ _ => rfl)
  have hUV (t : ℝ) (ht : t ∈ Ico 0 T) :
      ∀ᵐ y ∂ν, F (S.total (f t)) y = S.coord (f t) y ∧
        F (S.total (z t)) y = S.coord (z t) y :=
    (S.coe_total (hf.summable ht)).and (S.coe_total (hz.summable ht))
  have hpow : ∀ q : ℝ, 0 ≤ q → ∀ t ∈ Ico 0 T,
      InPower F ω q (S.total (f t)) ∧ InPower F ω q (S.total (z t)) :=
    fun _ hq _ ht => ⟨hf.inPower hq ht, hz.inPower hq ht⟩
  have hedge (j : ℕ) (t : ℝ) (ht : t ∈ Ico (τ j) (τ (j + 1))) :
      ∃ (X : H) (x y : S.Profile), Multiplies F ω (S.total (f t)) X ∧
        HasSum (S.piece x) X ∧ HasSum (S.piece y) (S.total (z t)) ∧
        ∀ i, S.cell i ⊆ Ici (p j) ∨ ‖x i‖ ^ 2 + ‖y i‖ ^ 2 ≤ ε i := by
    have ht' : t ∈ Ico 0 T :=
      ⟨h₀ ▸ (hτ.monotone (Nat.zero_le j)).trans ht.1,
        ht.2.trans (hτ.gt_of_tendsto hlim (j+1))⟩
    have hh : 0 ≤ (1/2 : ℝ) := by norm_num
    have hX := hf.multiplies hh ht'
    norm_num at hX
    refine ⟨S.powerTotal (1/2) (f t), S.weighted (1/2) (f t), z t, hX,
      (hf.power_summable hh ht').hasSum, (hz.summable ht').hasSum, fun i => ?_⟩
    exact (hpass j t ht i).imp_left fun h _ hy => h.trans hy.1
  have hnorm := normalized_packets (U := fun t => S.total (f t))
    (V := fun t => S.total (z t)) (g := γ ∘ ω)
    (B := S.cell) (P := S.g) (a := S.lo) (b := S.hi)
    hA hfull hUV hpow hτ h₀ hlim hdiv hg
    (fun y => hg₀ _ (hA.2.1 y)) hG (fun y => hgG _ (hA.2.1 y)) hβ hE hinit hloss
    S.measurable_cell S.disjoint S.unit S.fixed S.ordered hε hs hsmall hedge
  simpa only [zero_div] using! hnorm

end Damping.SpectralTail
