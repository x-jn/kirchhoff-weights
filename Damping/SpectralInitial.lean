module

public import Damping.SpectralReconstruction
public import Damping.SpectralScale
public import Damping.SparseIdentify

@[expose] public section

/-!
# The time-zero pair of the reconstructed solution

When the deviation at time zero vanishes, the spectral amplitude on
each carrier is constant. The displacement is recovered after
multiplication by the actual frequency. Its high-frequency support
fixes the component in the kernel.
-/

noncomputable section
namespace Damping.Clusters
open Set MeasureTheory Filter Kirchhoff.Weights.Cluster
open Damping.Spectral Damping.Waits
open scoped ENNReal

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}
  {γ φ : ℝ → ℝ} {T β : ℝ}

namespace Windows
variable (S : Windows ι U ω)

theorem high_support {f : S.Profile} (hs : Summable (S.piece f)) :
    projection U ω S.meas (Ici 1) (S.total f) = S.total f :=
  Sparse.high_of_packets U ω S.meas S.positive (S.piece_fixed f) hs.hasSum

theorem scaled_series {f : S.Profile} {x : ι → ℝ} (b : ℝ)
    (hc : ∀ i, f i = ContinuousMap.const _ (x i))
    (hs : Summable (S.piece f)) :
    HasSum (fun i => (x i / b) • S.g i) (b⁻¹ • S.total f) := by
  refine (hs.hasSum.const_smul b⁻¹).congr_fun ?_
  intro i
  rw [piece,lift,hc i,packetCLM_const,smul_smul,div_eq_mul_inv,mul_comm]

end Windows

namespace Narrow
variable [CompleteSpace H] [Countable ι] {c r d : ι → ℝ}
  (F : Narrow ι U ω γ c r) (hβ' : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))
  {z : ℝ → ι → Pair} {h : ℝ → Curves (Balls β γ d r)}

/-- Both amplitude series refer to the same time-zero pair. -/
theorem initial {J : Set ℝ} (hJ : 0 ∈ J) (hr : F.windows.Controlled J z h)
    (h0 : h 0 = 0) :
    let P := (Real.sqrt β)⁻¹ • F.windows.total (F.displacement hβ' hd (z 0) (h 0))
    let Q := β⁻¹ • F.windows.total (F.V hβ' hd (z 0) (h 0))
    projection U ω F.meas (Ici 1) P = P ∧
      ∃ Z : H, Multiplies U ω P Z ∧
        HasSum (fun i => ((z 0 i).1 / Real.sqrt β) • F.g i) Z ∧
        HasSum (fun i => ((z 0 i).2 / β) • F.g i) Q := by
  have hx : ∀ i, F.X hβ' hd (z 0) (h 0) i = ContinuousMap.const _ (z 0 i).1 := by
    intro i
    apply ContinuousMap.ext
    intro x
    rw [X,Windows.position_apply,h0]
    exact add_zero _
  have hv : ∀ i, F.V hβ' hd (z 0) (h 0) i = ContinuousMap.const _ (z 0 i).2 := by
    intro i
    apply ContinuousMap.ext
    intro x
    rw [V,Windows.velocity_apply,h0]
    exact add_zero _
  have hP := F.displacement_rapid hβ' hd hr
  have hZ := hP.multiplies (q := 1/2) (by norm_num) hJ
  simp only [displacement,Windows.powerTotal_half_unweight,
    show (2 : ℝ) * (1/2) = 1 by norm_num,Real.rpow_one] at hZ
  refine ⟨?_,_,SpectralTail.scale_multiplier hZ (Real.sqrt β)⁻¹,?_,?_⟩
  · exact (map_smul (projection U ω F.meas (Ici 1)) _ _).trans
      (congrArg ((Real.sqrt β)⁻¹ • ·) (F.windows.high_support (hP.summable hJ)))
  · exact F.windows.scaled_series (x := fun i => (z 0 i).1) (Real.sqrt β) hx
      ((hr.position_rapid (F.curve hβ' hd)).summable hJ)
  · exact F.windows.scaled_series (x := fun i => (z 0 i).2) β hv
      ((F.velocity_rapid hβ' hd hr).summable hJ)

end Narrow

theorem Narrow.spectral_data [CompleteSpace H] {D : Type*} [Fintype D]
    {c r d : ℕ × D → ℝ} (F : Narrow (ℕ × D) U ω γ c r) (hβ' : β ≤ 1)
    (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))
    {z : ℝ → ℕ × D → Pair} {h : ℝ → Curves (Narrow.Balls β γ d r)}
    {J : Set ℝ} (hJ : 0 ∈ J) (hr : F.windows.Controlled J z h) (h0 : h 0 = 0)
    {R a A μ C : ℝ} {k : ℕ} (F₁ : D)
    (hφ : Weight φ) (hfin : Converges γ φ)
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ) (hC : 0 ≤ C) (hβ : 0 < β)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k-1))
    (hcap : ∀ i, F.windows.hi i ≤ A * freq R a i.1)
    (hcoeff : ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F₁) →
      (z 0 i).1 ^ 2 + (z 0 i).2 ^ 2 ≤
      (C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (i.1 - 1))) ^ 2) :
    let P := (Real.sqrt β)⁻¹ • F.windows.total (F.displacement hβ' hd (z 0) (h 0))
    let Q := β⁻¹ • F.windows.total (F.V hβ' hd (z 0) (h 0))
    projection U ω F.meas (Ici 1) P = P ∧ projection U ω F.meas (Ici 1) Q = Q ∧
    spectralMeasure U ω P + spectralMeasure U ω Q =
      Sparse.initialMeasure (fun i => spectralMeasure U ω (F.g i))
        (fun i => (z 0 i).1) (fun i => (z 0 i).2) β ∧
    ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
        ∂(spectralMeasure U ω P + spectralMeasure U ω Q)) < ∞ := by
  obtain ⟨hP,Z,hZ,hX,hV⟩ := F.initial hβ' hd hJ hr h0
  exact ⟨hP, Sparse.spectral_data_of_evolution U ω F.meas
    (x := fun i => (z 0 i).1) (v := fun i => (z 0 i).2)
    (a := F.windows.lo) (b := F.windows.hi) (g := F.g) F₁
    F.regular hφ hfin hR ha hA hμ hC hβ hk hshift
    F.windows.positive F.windows.ordered hcap F.windows.disjoint F.unit F.fixed
    hcoeff hP hZ hX hV⟩

end Damping.Clusters
