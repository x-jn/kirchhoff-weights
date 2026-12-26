module

public import Damping.SparseLift
public import Damping.SpectralStitch

@[expose] public section

/-!
# Identification with the time-zero pair of an evolution

The dynamics give the displacement after multiplication by the
frequency. Its high-frequency support makes the displacement unique,
including for operators with a nonzero kernel.
-/

noncomputable section
namespace Damping.Sparse

open Set Filter MeasureTheory Damping.Clusters Damping.Spectral Damping.Waits
open scoped ENNReal

variable {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (hω : Measurable ω)

theorem high_unique {u w z : E}
    (hu : projection U ω hω (Ici 1) u = u) (hw : projection U ω hω (Ici 1) w = w)
    (hu' : Multiplies U ω u z) (hw' : Multiplies U ω w z) : u = w := by
  apply U.injective
  apply Lp.ext
  filter_upwards [hu',hw',fixed_ae_zero U ω hω measurableSet_Ici hu,
    fixed_ae_zero U ω hω measurableSet_Ici hw] with y h₁ h₂ h₃ h₄
  by_cases hy : ω y ∈ Ici (1 : ℝ)
  · exact mul_left_cancel₀ (zero_lt_one.trans_le hy).ne' (h₁.symm.trans h₂)
  exact (h₃ hy).trans (h₄ hy).symm

theorem position_frequency {a b β : ℝ} {g : E} (ha : 1 ≤ a) (hab : a ≤ b) (hβ : 0 < β)
    (hg : projection U ω hω (Icc a b) g = g) (x : ℝ) :
    Multiplies U ω (packetPosition U ω hω g ha hab hβ x) ((x / Real.sqrt β) • g) := by
  let k : C(↥(Icc a b),ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  have heq : k * profile ha b hβ x = ContinuousMap.const _ (x / Real.sqrt β) := by
    ext t
    change t.1 * (x / (Real.sqrt β * t.1)) = x / Real.sqrt β
    have ht := zero_lt_one.trans_le (ha.trans t.property.1)
    rw [← div_div, mul_div_cancel₀ _ ht.ne']
  have hm := packetCLM_multiplies U ω hω g hab hg (w := id) (k := k)
    (fun _ => rfl) (profile ha b hβ x)
  rw [heq,packetCLM_const] at hm
  exact hm

/-- One pair already obtained from an evolution. The only input on the
position is its frequency-multiplied series and the high projection. -/
theorem spectral_data_of_evolution [CompleteSpace E] {D : Type*} [Fintype D]
    {γ φ : ℝ → ℝ} {R r A μ C β : ℝ} {k : ℕ} {x v : ℕ × D → ℝ}
    {a b : ℕ × D → ℝ} {g : ℕ × D → E} (F : D)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hR : 1 ≤ R) (hr : 1 < r) (hA : 1 ≤ A) (hμ : 0 < μ) (hC : 0 ≤ C) (hβ : 0 < β)
    (hk : 1 ≤ k) (hshift : A ≤ r ^ (k-1))
    (ha : ∀ i, 1 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hcap : ∀ i : ℕ × D, b i ≤ A * freq R r i.1)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hn : ∀ i, ‖g i‖ = 1)
    (hg : ∀ i, projection U ω hω (Icc (a i) (b i)) (g i) = g i)
    (hcoeff : ∀ i : ℕ × D, 1 ≤ i.1 → i ≠ (1,F) → x i ^ 2 + v i ^ 2 ≤
      (C * Real.exp (-μ * long γ φ (tail γ φ) R r A k (i.1 - 1))) ^ 2)
    {u₀ v₀ z₀ : E} (hP : projection U ω hω (Ici 1) u₀ = u₀)
    (hz : Multiplies U ω u₀ z₀)
    (hx : HasSum (fun i => (x i / Real.sqrt β) • g i) z₀)
    (hv : HasSum (fun i => (v i / β) • g i) v₀) :
    projection U ω hω (Ici 1) v₀ = v₀ ∧
    spectralMeasure U ω u₀ + spectralMeasure U ω v₀ =
      initialMeasure (fun i => spectralMeasure U ω (g i)) x v β ∧
    ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
        ∂(spectralMeasure U ω u₀ + spectralMeasure U ω v₀)) < ∞ := by
  obtain ⟨u',v',hu',hv',hPu',hPv',hi⟩ :=
    spectral_data_of_prepared U ω hω F hγ hφ hfin hR hr hA hμ hC hβ hk hshift
      ha hab hcap hd hn hg hcoeff
  have hz' : Multiplies U ω u' z₀ :=
    multiplies_hasSum U ω hω (fun _ => measurableSet_Icc) hd
      (fun i => position_fixed U ω hω (g i) (ha i) (hab i) hβ (hg i) (x i)) hu'
      (fun i => position_frequency U ω hω (ha i) (hab i) hβ (hg i) (x i)) hx
  rw [high_unique U ω hω hP hPu' hz hz',hv.unique hv']
  exact ⟨hPv',initial_measure_eq U ω hω ha hab hd hg hβ x v hu' hv',hi⟩

end Damping.Sparse
