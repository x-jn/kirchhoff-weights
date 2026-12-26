module

public import Damping.UniquenessFinite
public import Damping.UniquenessPhysical

@[expose] public section

/-!
# Finite budgets imply the physical terminal statements

The compactness step and the finite construction remain explicit inputs.
The prefix inequalities are imposed only up to fixed nodes, eventually
in the approximation index. In particular no uniform convergence at the
terminal time is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Clusters Damping.Spectral

variable {H Y ι α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [Countable ι] [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {S : Windows ι F ω} {L : H →ₗ.[ℝ] H}
  {l : Filter α} [l.NeBot] {β T E δ : ℝ} {τ p : ℕ → ℝ} {τN : α → ℕ → ℝ}
  {A : ℕ → Finset ι} {b : ι → ℝ} {x z : ℝ → S.Profile} {X Z : α → ℝ → S.Profile}
  {γ c : ℝ → ℝ}

theorem finite_packet_passage (hL : Represents L F ω)
    (hγ : Damping.RegularDamping γ)
    (hx : S.Rapid (Ico 0 T) x) (hz : S.Rapid (Ico 0 T) z)
    (hmot : S.PairMotion (Ico 0 T) (fun r => Real.sqrt β * γ r) c x z)
    (hc : EqOn c (fun t => β + ‖S.total (x t)‖ ^ 2) (Ico 0 T))
    (hβ : 0 < β) (hE : 0 < E) (hδ : δ ≤ E / 2) (hdiv : Tendsto p atTop atTop)
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hN₀ : ∀ᶠ n in l, τN n 0 = 0) (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j)))
    (hX : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => X n t i) l (𝓝 (x t i)))
    (hZ : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => Z n t i) l (𝓝 (z t i)))
    (hinit : ∀ᶠ n in l, packetEnergy S β (X n 0) (Z n 0) = E)
    (hret : ∀ j, ∀ᶠ n in l, ∀ t ∈ Icc 0 (τN n j),
      E - δ ≤ packetEnergy S β (X n t) (Z n t))
    (hfreq : ∀ j, ∀ i ∈ A j, p j ≤ S.lo i)
    (hb₀ : ∀ i, 0 ≤ b i) (hb : Summable b)
    (hsmall : 2 * (∑' i, b i) ^ 2 ≤ retained E β / 2)
    (hpass : ∀ j, ∀ᶠ n in l, ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j,
      ‖X n t i‖ ≤ b i ∧ ‖Z n t i‖ ≤ b i) :
    let T' := Real.sqrt β * T
    let U := physicalU S β x
    let V := physicalV S β z
    let D := physicalPower S β γ z
    Evolution F ω (γ ∘ ω) (fun r => 1+r) (Ico 0 T') (U 0) (V 0) U V ∧
    OperatorBlowup F ω T' U V ∧
    IntegrableOn D (Ico 0 T') ∧ 4 * (∫ r in Ico 0 T', D r) ≤ δ / β ^ 2 ∧
    ∀ J : Set ℝ, J.OrdConnected → T' ∈ J →
      ¬ ∃ W R, Evolution F ω (γ ∘ ω) (fun r => 1+r) J (U 0) (V 0) W R := by
  obtain ⟨hi,hr,ε,hε,hs,hs',hp⟩ := finite_window_bounds hx hz hτ h₀ hlim hN₀ hN
    hX hZ hinit hret hfreq hb₀ hb hsmall hpass
  exact physical_windows hL hγ hx hz hmot hc hτ h₀ hlim hdiv hβ hE hδ hi hr hε hs hs' hp

/-- At the paper's normalization, these two explicit upper bounds suffice
for the energy and passive estimates. -/
theorem paper_budgets {d M : ℝ} (hd : d ≤ 1/4) (hM : M ∈ Icc (0:ℝ) (1/5)) :
    d ≤ (1001/2000 : ℝ) / 2 ∧ 2 * M ^ 2 ≤ retained (1001/2000) (1/2000) / 2 := by
  have h := pow_le_pow_left₀ hM.1 hM.2 2
  have h₀ : retained (1001/2000) (1/2000) = 1001/6000 := by
    norm_num [retained, max_def, min_def]
  rw [h₀]
  constructor <;> linarith

/-- The frequency tends to infinity along one fixed family of waits.
The threshold is chosen *after* the two vanishing bounds are supplied. -/
theorem eventual_budgets {D M : ℝ → ℝ}
    (hd : Tendsto D atTop (𝓝 0)) (hm : Tendsto M atTop (𝓝 0)) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      D R ≤ (1001/2000 : ℝ) / 2 ∧ 2 * (M R) ^ 2 ≤ retained (1001/2000) (1/2000) / 2 := by
  apply eventually_atTop.mp
  have hm' : Tendsto (fun R => |M R|) atTop (𝓝 0) := by simpa using hm.abs
  filter_upwards [hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hm'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/5))] with R hd' hm''
  simpa only [sq_abs] using
    paper_budgets (d := D R) (M := |M R|) (le_of_lt hd') ⟨abs_nonneg _,le_of_lt hm''⟩

end Damping.SpectralTail
