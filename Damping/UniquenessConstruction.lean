module

public import Damping.UniquenessMotion
public import Damping.UniquenessPassage
public import Damping.SpectralClassical

@[expose] public section

/-!
# From the finite cluster estimates to a single smooth physical solution

The input consists of prefix estimates for the true moment energy,
the finite equations, clock convergence and per-label local uniform
convergence. Rapid decay of the reconstructed graphs, the nonlinear
equations in the limit, loss and the terminal assertions are conclusions.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Weights Kirchhoff.Weights.Cluster Damping.SpectralTail
open scoped Topology

variable {ι Y H α : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r d : ι → ℝ}
  {β : ℝ} (F : Narrow ι U ω γ c r) (hβ : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))

open Damping.Spectral

variable [CompleteSpace H] {l : Filter α} [l.NeBot] {T : ℝ}
  {τ : ℕ → ℝ} {τN : α → ℕ → ℝ} {A : ℕ → Finset ι} {b : ι → ℝ}
  {Z : α → ℝ → ι → Pair} {G : α → ℝ → Curves (Balls β γ d r)}
  {z : ℝ → ι → Pair} {h : ℝ → Curves (Balls β γ d r)}

variable [Countable ι] {L : H →ₗ.[ℝ] H} {E δ : ℝ} {p : ℕ → ℝ}

theorem passage
    (hL : Represents L U ω) (hβ₀ : 0 < β)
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
    (hret : ∀ j, ∀ᶠ n in l, ∀ t ∈ Icc 0 (τN n j), E - δ ≤ F.momentEnergy hβ hd (Z n t) (G n t)) :
    let T' := Real.sqrt β * T
    let P := physicalU F.windows β (fun t => F.X hβ hd (z t) (h t))
    let Q := physicalV F.windows β (fun t => F.V hβ hd (z t) (h t))
    let D := physicalPower F.windows β γ (fun t => F.V hβ hd (z t) (h t))
    SmoothEvolution L U ω (γ ∘ ω) T' P Q ∧
    OperatorBlowup U ω T' P Q ∧
    IntegrableOn D (Ico 0 T') ∧ 4 * (∫ t in Ico 0 T', D t) ≤ δ / β ^ 2 ∧
    ∀ J : Set ℝ, J.OrdConnected → T' ∈ J →
      ¬ ∃ W R, Evolution U ω (γ ∘ ω) (fun r => 1+r) J (P 0) (Q 0) W R := by
  have hb : Summable b := by simpa only [pow_zero,one_mul] using hmom 0
  have hZ' (t : ℝ) (ht : t ∈ Ico 0 T) (i : ι) :
      Tendsto (fun n => Z n t i) l (𝓝 (z t i)) :=
    (hZ t ht i).tendsto_at (right_mem_Icc.mpr ht.1)
  have hG' (t : ℝ) (ht : t ∈ Ico 0 T) (i : ι) :
      Tendsto (fun n => G n t i) l (𝓝 (h t i)) :=
    (hG t ht i).tendsto_at (right_mem_Icc.mpr ht.1)
  have hr := controlled_of_approximants (S := F.windows) hz hh hτ h₀ hlim hN
    hZ' hG' hmom hpass
  have hm' := F.motion_of_approximants hβ hd hz hh hlim hN₀ hN hZ hG hm hpass hb
  let Xn := fun n t => F.X hβ hd (Z n t) (G n t)
  let Vn := fun n t => F.V hβ hd (Z n t) (G n t)
  have hX (t : ℝ) (ht : t ∈ Ico 0 T) (i : ι) :
      Tendsto (fun n => Xn n t i) l (𝓝 (F.X hβ hd (z t) (h t) i)) :=
    F.tendsto_X hβ hd (Z := fun n => Z n t) (G := fun n => G n t)
      (z := z t) (h := h t) (i := i) (hZ' t ht i) (hG' t ht i)
  have hV (t : ℝ) (ht : t ∈ Ico 0 T) (i : ι) :
      Tendsto (fun n => Vn n t i) l (𝓝 (F.V hβ hd (z t) (h t) i)) :=
    F.tendsto_V hβ hd (Z := fun n => Z n t) (G := fun n => G n t)
      (z := z t) (h := h t) (i := i) (hZ' t ht i) (hG' t ht i)
  have hp (j : ℕ) : ∀ᶠ n in l, ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j,
      ‖Xn n t i‖ ≤ b i ∧ ‖Vn n t i‖ ≤ b i :=
    (hpass j).mono fun _ hn t ht i hi => F.profile_bounds hβ hd _ _ _ (hn t ht i hi)
  have heq := F.momentEnergy_of_prefix hβ hd hτ hN₀ hN hb hpass
  have hi : ∀ᶠ n in l, packetEnergy F.windows β (Xn n 0) (Vn n 0) = E := by
    filter_upwards [hinit,hN₀,heq 0] with n hn hn₀ hen
    exact (hen 0 ⟨le_rfl,hn₀.ge⟩).symm.trans hn
  have he (j : ℕ) : ∀ᶠ n in l, ∀ t ∈ Icc 0 (τN n j),
      E - δ ≤ packetEnergy F.windows β (Xn n t) (Vn n t) := by
    filter_upwards [hret j,heq j] with n hn hen t ht
    exact (hn t ht).trans_eq (hen t ht)
  have hc := F.pair_motion hβ hd hm'
  have hT : 0 < T := h₀ ▸ hτ.gt_of_tendsto hlim 0
  obtain ⟨_,hout⟩ := finite_packet_passage (S := F.windows) (X := Xn) (Z := Vn)
    hL F.regular (hr.position_rapid (F.curve hβ hd)) (hr.velocity_rapid (F.curve hβ hd)) hc
    (fun _ ht => congrArg (β + ·) (F.strain_eq hβ hd hr ht))
    hβ₀ hE hδ hdiv hτ h₀ hlim hN₀ hN hX hV hi he hfreq hb₀ hb hsmall hp
  exact ⟨F.classical hβ hd hL hT hβ₀ hr hm',hout⟩

end Damping.Clusters.Narrow
