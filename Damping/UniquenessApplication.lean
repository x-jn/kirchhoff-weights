module

public import Damping.UniquenessKernel
public import Damping.UniquenessLimits
public import Damping.UniquenessPacket
public import Damping.UniquenessRelay
public import Damping.UniquenessEscape
public import Damping.Statement

@[expose] public section

/-!
# Terminal consequences for the physically normalized solution

This is a conditional end of the argument. The construction must supply
a normalized solution, convergence of its packet series, bounds on
the passive profiles and a bound on the actual accumulated loss. No
positive lower bound on an individual packet or on the active mass is
assumed. All orders use the same solution, clock and initial data.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Spectral Damping.Clusters Damping.Local

variable {H Y ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H}
  {u v : ℝ → Y → ℝ} {u₀ v₀ : Y → ℝ} {U V : ℝ → H}
  {T E β G : ℝ} {τ p : ℕ → ℝ}

theorem normalized_packets (hA : Represents A F ω)
    (hsol : IsSolution ν ω (fun y => Real.sqrt β * g y) (fun s => β + s)
      (Ico 0 T) 0 u₀ v₀ u v)
    (hUV : ∀ t ∈ Ico 0 T, ∀ᵐ y ∂ν, F (U t) y = u t y ∧ F (V t) y = v t y)
    (hpow : ∀ q : ℝ, 0 ≤ q → ∀ t ∈ Ico 0 T,
      InPower F ω q (U t) ∧ InPower F ω q (V t))
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hdiv : Tendsto p atTop atTop)
    (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y)
    (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
    (hβ : 0 < β) (hE : 0 < E) (hinit : Energy.total ν ω (fun s => β + s) u₀ v₀ = E)
    (hloss : ∀ t ∈ Ico 0 T, 4 * (∫ r in (0 : ℝ)..t,
      ∫ y, (Real.sqrt β * g y) * ‖v r y‖ ^ 2 ∂ν) ≤ E / 2)
    {B : ι → Set ℝ} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    {P : ι → H} (hP : ∀ i, ‖P i‖ = 1)
    (hloc : ∀ i, projection F ω hA.1 (B i) (P i) = P i)
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) {ε : ι → ℝ}
    (hε : ∀ i, 0 ≤ ε i) (hs : Summable ε) (hsmall : ∑' i, ε i ≤ retained E β / 2)
    (hedge : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)),
      ∃ (X : H) (x z : ∀ i, C(↥(Icc (a i) (b i)), ℝ)), Multiplies F ω (U t) X ∧
        HasSum (fun i => packetCLM F ω hA.1 (P i) (hab i) (x i)) X ∧
        HasSum (fun i => packetCLM F ω hA.1 (P i) (hab i) (z i)) (V t) ∧
        ∀ i, B i ⊆ Ici (p j) ∨ ‖x i‖ ^ 2 + ‖z i‖ ^ 2 ≤ ε i) :
    let c := Real.sqrt β
    let T' := c * T
    let u' := fun t y => c⁻¹ • u (t / c) y
    let v' := fun t y => β⁻¹ • v (t / c) y
    let U' := fun t => c⁻¹ • U (t / c)
    let V' := fun t => β⁻¹ • V (t / c)
    IsSolution ν ω g (fun s => 1 + s) (Ico 0 T') 0
      (fun y => c⁻¹ • u₀ y) (fun y => β⁻¹ • v₀ y) u' v' ∧
    (∀ t ∈ Ico 0 T', ∀ᵐ y ∂ν, F (U' t) y = u' t y ∧ F (V' t) y = v' t y) ∧
    OperatorBlowup F ω T' U' V' ∧ Escapes ν ω T' (fun t y => ω y • u' t y) v' ∧
    ∀ J : Set ℝ, J.OrdConnected → T' ∈ J → ∀ p₀ q₀,
      (fun y => c⁻¹ • u₀ y) =ᵐ[ν] p₀ → (fun y => β⁻¹ • v₀ y) =ᵐ[ν] q₀ →
      ¬ ∃ w z, IsSolution ν ω g (fun s => 1 + s) J 0 p₀ q₀ w z := by
  have hb := Real.sqrt_pos.mpr hβ
  have hg' : ∀ y, Real.sqrt β * g y ≤ Real.sqrt β * G * (1 + ω y) := by
    intro y
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgG y) hb.le
  have hlow (j : ℕ) (t : ℝ) (ht : t ∈ Ico (τ j) (τ (j + 1))) :
      ∃ X : H, Multiplies F ω (U t) X ∧ ‖projection F ω hA.1 (Iio (p j)) X‖ ^ 2 +
        ‖projection F ω hA.1 (Iio (p j)) (V t)‖ ^ 2 ≤ retained E β / 2 := by
    obtain ⟨X,x,z,hX,hx,hz,halt⟩ := hedge j t ht
    exact ⟨X,hX,(low_bound_of_packets hA.1 hB hd hP hloc hab hx hz hε hs halt).trans hsmall⟩
  obtain ⟨hbl, he, _⟩ := retained_solution hA hsol hUV hpow hτ h₀ hlim hdiv
    (measurable_const.mul hg) (fun y => mul_nonneg hb.le (hg₀ y)) (mul_nonneg hb.le hG)
    hg' hβ hE hinit hloss hlow
  refine ⟨hsol.normalization hβ hA.1 hA.2.1, ?_, hbl.normalization hβ,
    hsol.normalized_escape hβ hA.1 hA.2.1 he,
    fun _ hJ hT _ _ hp hq =>
      hsol.normalized_no_extension hβ hA.1 hA.2.1 hg₀ he hJ hT hp hq⟩
  intro t ht
  let r := t / Real.sqrt β
  change ∀ᵐ y ∂ν, F ((Real.sqrt β)⁻¹ • U r) y = (Real.sqrt β)⁻¹ • u r y ∧
    F (β⁻¹ • V r) y = β⁻¹ • v r y
  rw [map_smul, map_smul]
  filter_upwards [Lp.coeFn_smul (Real.sqrt β)⁻¹ (F (U r)), Lp.coeFn_smul β⁻¹ (F (V r)),
    hUV r (scaled_time_mem hb ht)] with y h₁ h₂ hy
  rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, hy.1, hy.2]
  exact ⟨rfl,rfl⟩

end Damping.SpectralTail
