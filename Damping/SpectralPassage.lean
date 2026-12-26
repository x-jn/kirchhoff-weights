module

public import Damping.SpectralUniversalLoss
public import Damping.SpectralData
public import Damping.UniquenessConstruction

@[expose] public section

/-!
# Conditional passage from prefix estimates to all physical conclusions

The hypotheses describe a convergent family of prefix motions. The
energy, clock, passive and initial coefficient estimates occur on the
finite prefixes, each eventually for the indicated label or edge.
No spectral equation, data bound or terminal property of the limiting
trajectory is assumed.
-/

noncomputable section
namespace Damping.Clusters.Narrow
open MeasureTheory Set Filter Kirchhoff.Weights.Cluster Damping.SpectralTail
open scoped Topology ContDiff InnerProductSpace

universe v

variable {ι Y H α : Type*} [Fintype ι] [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ρ : Y → ℝ} {γ φ : ℝ → ℝ} {c r d : (ℕ × ι) → ℝ}
  {β : ℝ} (F : Narrow (ℕ × ι) U ρ γ c r) (hβ : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))

open Damping.Spectral

variable [CompleteSpace H] {l : Filter α} [l.NeBot] {T : ℝ}
  {τ : ℕ → ℝ} {τN : α → ℕ → ℝ} {A : ℕ → Finset (ℕ × ι)} {b : (ℕ × ι) → ℝ}
  {Z : α → ℝ → (ℕ × ι) → Pair} {G : α → ℝ → Curves (Balls β γ d r)}
  {z : ℝ → (ℕ × ι) → Pair} {h : ℝ → Curves (Balls β γ d r)}

variable {L : H →ₗ.[ℝ] H} {E δ : ℝ} {p : ℕ → ℝ}

theorem passage_data
    (hSelf : IsSelfAdjoint L) (hnn : Nonnegative L)
    (hL : Represents L U ρ) (hβ₀ : 0 < β)
    (hE : 0 < E) (hδ : δ ≤ E / 2) (hdiv : Tendsto p atTop atTop)
    (hτ : StrictMono τ) (h₀ : τ 0 = 0)
    (hz : ∀ i, ContinuousOn (fun t => z t i) (Ico 0 T))
    (hh : ∀ i, ContinuousOn (fun t => h t i) (Ico 0 T))
    (hlim : Tendsto τ atTop (𝓝 T)) (hN₀ : ∀ᶠ n in l, τN n 0 = 0)
    (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j)))
    (hZ : ∀ a ∈ Ico 0 T, ∀ i,
      TendstoUniformlyOn (fun n t => Z n t i) (fun t => z t i) l (Icc 0 a))
    (hG : ∀ a ∈ Ico 0 T, ∀ i,
      TendstoUniformlyOn (fun n t => G n t i) (fun t => h t i) l (Icc 0 a))
    (hm : ∀ j, ∀ᶠ n in l, F.Motion hβ hd (Icc 0 (τN n j)) (Z n) (G n))
    (hpass : ∀ j, ∀ᶠ n in l, ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j,
      ‖Z n t i‖ + ‖G n t i‖ ≤ b i)
    (hfreq : ∀ j, ∀ i ∈ A j, p j ≤ F.windows.lo i)
    (hb₀ : ∀ i, 0 ≤ b i) (hmom : ∀ k : ℕ, Summable (fun i => F.windows.hi i ^ k * b i))
    (hsmall : 2 * (∑' i, b i) ^ 2 ≤ retained E β / 2)
    (hinit : ∀ᶠ n in l, F.momentEnergy hβ hd (Z n 0) (G n 0) = E)
    (hret : ∀ j, ∀ᶠ n in l, ∀ t ∈ Icc 0 (τN n j), E - δ ≤ F.momentEnergy hβ hd (Z n t) (G n t))
    (hzero : ∀ i, ∀ᶠ n in l, G n 0 i = 0)
    {R a M μ C : ℝ} {k : ℕ} (F₁ : ι)
    (hφ : Weight φ) (hfin : Converges γ φ)
    (hR : 1 ≤ R) (ha : 1 < a) (hM : 1 ≤ M) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hk : 1 ≤ k) (hshift : M ≤ a ^ (k-1))
    (hcap : ∀ i, F.windows.hi i ≤ M * Waits.freq R a i.1)
    (hcoeff : ∀ i : ℕ × ι, 1 ≤ i.1 → i ≠ (1,F₁) → ∀ᶠ n in l,
      (Z n 0 i).1 ^ 2 + (Z n 0 i).2 ^ 2 ≤
      (C * Real.exp (-μ * Waits.long γ φ (Waits.tail γ φ) R a M k (i.1-1))) ^ 2) :
    let T' := Real.sqrt β * T
    let P := physicalU F.windows β (fun t => F.X hβ hd (z t) (h t))
    let Q := physicalV F.windows β (fun t => F.V hβ hd (z t) (h t))
    0 < T' ∧
    SmoothEvolution L U ρ (γ ∘ ρ) T' P Q ∧
    OperatorBlowup U ρ T' P Q ∧
    (∀ᵐ x ∂intrinsicMeasure hSelf hnn (P 0), 1 ≤ x) ∧
    (∀ᵐ x ∂intrinsicMeasure hSelf hnn (Q 0), 1 ≤ x) ∧
    intrinsicMeasure hSelf hnn (P 0) + intrinsicMeasure hSelf hnn (Q 0) =
      Sparse.initialMeasure (fun i => intrinsicMeasure hSelf hnn (F.g i))
        (fun i => (z 0 i).1) (fun i => (z 0 i).2) β ∧
    (∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
        ∂(intrinsicMeasure hSelf hnn (P 0) + intrinsicMeasure hSelf hnn (Q 0))) < ⊤) ∧
    ∃ D : ℝ → H, ContDiffOn ℝ ∞ D (Ico 0 T') ∧
      IntegrableOn (fun t => ⟪D t,Q t⟫_ℝ) (Ico 0 T') ∧
      4 * (∫ t in Ico 0 T', ⟪D t,Q t⟫_ℝ) ≤ δ / β ^ 2 ∧
    ∀ (Y₁ : Type v) [MeasurableSpace Y₁] (ν₁ : Measure Y₁)
      (V : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν₁) (ξ : Y₁ → ℝ), Represents L V ξ →
    (∀ t ∈ Ico 0 T', Multiplies V (γ ∘ ξ) (Q t) (D t) ∧
      Integrable (fun y => γ (ξ y) * ‖V (Q t) y‖ ^ 2) ν₁ ∧
      (∫ y, γ (ξ y) * ‖V (Q t) y‖ ^ 2 ∂ν₁) = ⟪D t,Q t⟫_ℝ) ∧
    SmoothEvolution L V ξ (γ ∘ ξ) T' P Q ∧
    OperatorBlowup V ξ T' P Q ∧
    (∀ J : Set ℝ, J.OrdConnected → ∀ R S,
      Evolution V ξ (γ ∘ ξ) (fun s => 1+s) J (P 0) (Q 0) R S →
        ∀ t ∈ Ico 0 T' ∩ J, P t = R t ∧ Q t = S t) ∧
    (∀ J : Set ℝ, J.OrdConnected → T' ∈ J →
      ¬ ∃ R S, Evolution V ξ (γ ∘ ξ) (fun s => 1+s) J (P 0) (Q 0) R S) ∧
    ∀ J : Set ℝ, J.OrdConnected → T' ∈ J → ∀ f g : Y₁ → ℝ,
      ⇑(V (P 0)) =ᵐ[ν₁] f → ⇑(V (Q 0)) =ᵐ[ν₁] g →
      ¬ ∃ u v, Local.IsSolution ν₁ ξ (γ ∘ ξ) (fun s => 1+s) J 0 f g u v := by
  have hT : 0 < T := h₀ ▸ hτ.gt_of_tendsto hlim 0
  have ht : (0 : ℝ) ∈ Ico 0 T := left_mem_Ico.mpr hT
  have hZ' (t : ℝ) (ht : t ∈ Ico 0 T) (i) :
      Tendsto (fun n => Z n t i) l (𝓝 (z t i)) :=
    (hZ t ht i).tendsto_at (right_mem_Icc.mpr ht.1)
  have hG' (t : ℝ) (ht : t ∈ Ico 0 T) (i) :
      Tendsto (fun n => G n t i) l (𝓝 (h t i)) :=
    (hG t ht i).tendsto_at (right_mem_Icc.mpr ht.1)
  have hr := controlled_of_approximants (S := F.windows) hz hh hτ h₀ hlim hN
    hZ' hG' hmom hpass
  have h₁ : h 0 = 0 := by
    funext i
    have he : (fun n => G n 0 i) =ᶠ[l] (fun _ => 0) := hzero i
    exact tendsto_nhds_unique (hG' 0 ht i) (tendsto_const_nhds.congr' he.symm)
  have hc (i : ℕ × ι) (hi : 1 ≤ i.1) (he : i ≠ (1,F₁)) :
      (z 0 i).1 ^ 2 + (z 0 i).2 ^ 2 ≤
        (C * Real.exp (-μ * Waits.long γ φ (Waits.tail γ φ) R a M k (i.1-1))) ^ 2 := by
    have hx : Tendsto (fun n => (Z n 0 i).1) l (𝓝 (z 0 i).1) :=
      (continuous_fst.tendsto _).comp (hZ' 0 ht i)
    have hv : Tendsto (fun n => (Z n 0 i).2) l (𝓝 (z 0 i).2) :=
      (continuous_snd.tendsto _).comp (hZ' 0 ht i)
    exact le_of_tendsto ((hx.pow 2).add (hv.pow 2)) (hcoeff i hi he)
  obtain ⟨hp,hq,hpair,hdata⟩ := F.intrinsic_data hβ hd hL hSelf hnn ht hr h₁ F₁
    hφ hfin hR ha hM hμ hC hβ₀ hk hshift hcap hc
  obtain ⟨hs,hbl,hi,hl,_⟩ := F.passage hβ hd hL hβ₀ hE hδ hdiv hτ h₀ hz hh hlim hN₀
    hN hZ hG hm hpass hfreq hb₀ hmom hsmall hinit hret
  have hD := hs.physical_loss (F.velocity_rapid hβ hd hr) hβ₀ hi hl
  refine ⟨hbl.1,hs,hbl,?_,?_,?_,?_,hs.universal_loss hbl hSelf hnn F.regular hD⟩
  · simpa only [physicalU,zero_div] using! hp
  · simpa only [physicalV,zero_div] using! hq
  · simpa only [physicalU,physicalV,zero_div] using! hpair
  · simpa only [physicalU,physicalV,zero_div] using! hdata

end Damping.Clusters.Narrow
