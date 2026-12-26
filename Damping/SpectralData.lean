module

public import Damping.SpectralClassical
public import Damping.SpectralInitial
public import Damping.CyclicProjection
public import Damping.SparseDomains

@[expose] public section

/-!
# Intrinsic initial spectral measure of the smooth trajectory

The scaling in the graph equation is also used in the spectral law.
The law of the pair is obtained before the radius and power are chosen.
The only frequency cap concerns the actual windows.
-/

noncomputable section
namespace Damping.Clusters
open Set MeasureTheory Filter Kirchhoff.Weights.Cluster
open Damping.Spectral Damping.Waits
open scoped ENNReal

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {B : H →ₗ.[ℝ] H}
  {γ φ : ℝ → ℝ} {T β : ℝ}

theorem Narrow.intrinsic_data [CompleteSpace H] {D : Type*} [Fintype D]
    {c r d : ℕ × D → ℝ} (F : Narrow (ℕ × D) U ω γ c r) (hβ' : β ≤ 1)
    (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))
    {z : ℝ → ℕ × D → Pair} {h : ℝ → Curves (Narrow.Balls β γ d r)}
    (hU : Represents B U ω) (hB : IsSelfAdjoint B) (hn : Nonnegative B)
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
    (∀ᵐ x ∂intrinsicMeasure hB hn P, 1 ≤ x) ∧
    (∀ᵐ x ∂intrinsicMeasure hB hn Q, 1 ≤ x) ∧
    intrinsicMeasure hB hn P + intrinsicMeasure hB hn Q =
      Sparse.initialMeasure (fun i => intrinsicMeasure hB hn (F.g i))
        (fun i => (z 0 i).1) (fun i => (z 0 i).2) β ∧
    ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
        ∂(intrinsicMeasure hB hn P + intrinsicMeasure hB hn Q)) < ∞ := by
  obtain ⟨hP,hQ,hpair,hdata⟩ := F.spectral_data hβ' hd hJ hr h0 F₁
    hφ hfin hR ha hA hμ hC hβ hk hshift hcap hcoeff
  refine ⟨(hU.clusterFixed_iff hB hn measurableSet_Ici _).mp hP,
    (hU.clusterFixed_iff hB hn measurableSet_Ici _).mp hQ,?_⟩
  simp only [Sparse.intrinsic_of_packets hU hB hn]
  exact ⟨hpair,hdata⟩

theorem Narrow.classical_data [CompleteSpace H] {D : Type*} [Fintype D]
    {c r d : ℕ × D → ℝ} (F : Narrow (ℕ × D) U ω γ c r) (hβ' : β ≤ 1)
    (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))
    {z : ℝ → ℕ × D → Pair} {h : ℝ → Curves (Narrow.Balls β γ d r)}
    (hU : Represents B U ω) (hB : IsSelfAdjoint B) (hn : Nonnegative B)
    (hT : 0 < T) (hr : F.windows.Controlled (Ico 0 T) z h)
    (hm : F.Motion hβ' hd (Ico 0 T) z h) (h0 : h 0 = 0)
    {R a A μ C : ℝ} {k : ℕ} (F₁ : D)
    (hφ : Weight φ) (hfin : Converges γ φ)
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ) (hC : 0 ≤ C) (hβ : 0 < β)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k-1))
    (hcap : ∀ i, F.windows.hi i ≤ A * freq R a i.1)
    (hcoeff : ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F₁) →
      (z 0 i).1 ^ 2 + (z 0 i).2 ^ 2 ≤
      (C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (i.1 - 1))) ^ 2) :
    let b := Real.sqrt β
    let P := fun t => b⁻¹ • F.windows.total (F.displacement hβ' hd (z (t/b)) (h (t/b)))
    let Q := fun t => β⁻¹ • F.windows.total (F.V hβ' hd (z (t/b)) (h (t/b)))
    SmoothEvolution B U ω (γ ∘ ω) (b*T) P Q ∧
    (∀ᵐ x ∂intrinsicMeasure hB hn (P 0), 1 ≤ x) ∧
    (∀ᵐ x ∂intrinsicMeasure hB hn (Q 0), 1 ≤ x) ∧
    intrinsicMeasure hB hn (P 0) + intrinsicMeasure hB hn (Q 0) =
      Sparse.initialMeasure (fun i => intrinsicMeasure hB hn (F.g i))
        (fun i => (z 0 i).1) (fun i => (z 0 i).2) β ∧
    ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
        ∂(intrinsicMeasure hB hn (P 0) + intrinsicMeasure hB hn (Q 0))) < ∞ := by
  refine ⟨F.classical hβ' hd hU hT hβ hr hm,?_⟩
  simp only [zero_div]
  exact F.intrinsic_data hβ' hd hU hB hn (left_mem_Ico.mpr hT) hr h0 F₁
    hφ hfin hR ha hA hμ hC hβ hk hshift hcap hcoeff

end Damping.Clusters
