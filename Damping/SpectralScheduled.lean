module

public import Damping.SpectralReadings
public import Damping.SpectralEnvelope
public import Damping.SpectralFinite

@[expose] public section

/-!
# Passing from the prescribed schedule to the operator example

The width and array may depend on the chosen waiting family. The
scale is selected last, after all constants of the dynamical estimates
have been fixed. The construction needs only cofinally many scales.
-/

noncomputable section
namespace Damping.Clusters
open Set MeasureTheory Filter Kirchhoff.Cascade
open Damping.Waits (freq short long tail ups Admissible)
open Kirchhoff.Unified
open Kirchhoff.Unified.Join (envelope)

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def ScheduledAt (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ)
    (γ φ : ℝ → ℝ) (a M L : ℝ) (k K : ℕ) (Ω₀ : Label → ℝ) (C₀ : ℝ) : Prop :=
    ∃ α C β E D : ℝ, 0 < α ∧ 0 ≤ C ∧ 0 < β ∧ ∃ hβ : β ≤ 1,
    0 < E ∧ ∃ᶠ R : ℝ in atTop,
      let S := short γ R a M
      let W := long γ φ (tail γ φ) R a M k
      let V := ups γ R a M
      let r := fun i : Label => freq R a i.1
      Stage.Ready a R α V S W K →
      ∀ c : Label → ℝ, (∀ i, |c i - R * Ω₀ i| ≤ C₀) →
        ∀ N : Narrow Label U ω γ c r, N.Readings φ a R M L k →
          PrefixFamily N hβ E (D * Stage.total a R V W) (envelope C α S) W

def ScheduledConstruction (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ)
    (γ φ : ℝ → ℝ) (a M L : ℝ) (k K : ℕ) (Ω₀ : Label → ℝ) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ScheduledAt U ω γ φ a M L k K Ω₀ C₀

theorem FiniteConstruction.scheduled {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}
    {γ φ : ℝ → ℝ} {a M L θ : ℝ} {k K : ℕ} {Ω₀ : Label → ℝ}
    (h : FiniteConstruction U ω γ φ a K Ω₀) (hM : 1 ≤ M) (hθ : 0 < θ)
    (hθ' : θ < 1) (hreg : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hk : 1 ≤ k) (hshift : M ≤ a ^ (k-1)) (had : Admissible γ φ a M θ k) :
    ScheduledConstruction U ω γ φ a M L k K Ω₀ := by
  intro C₀ hC₀
  obtain ⟨α,C,β,E,D,hα,hC,hβ₀,hβ,hE,hpre⟩ :=
    h M θ k hM hθ hθ' hreg hk hshift had C₀ hC₀
  refine ⟨α,C,β,E,D,hα,hC,hβ₀,hβ,hE,hpre.mono ?_⟩
  intro R hR _ _ _ _ hs c hc N hN
  exact hR hs c hc N hN.cap hN.active

end Damping.Clusters

namespace Damping.Spectral
open Set MeasureTheory Filter Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.PassiveRoute Kirchhoff.Weights.Coupled
open Damping.Clusters
open Damping.Waits (freq Admissible)
open Kirchhoff.Unified.Select (WindowBounds)
open Kirchhoff.Unified

universe u
variable {p K k : ℕ} [NeZero p] {a f g lo hi M L θ : ℝ} {σ : Type*}
    {F : Family σ} {z : Param p}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ}

theorem example_of_schedule_at {C₀ : ℝ} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}
    (hA : IsSelfAdjoint A) (hn : Nonnegative A) (hU : Represents A U ω)
    (hrel : ∃ D > (0:ℝ), ∀ t : ℝ, D ≤ t →
      ∃ x ∈ Kirchhoff.Weights.frequencySpectrum A, |x - t| ≤ C₀)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hz : Chosen F a f g lo hi K z)
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hshift : M ≤ a ^ (k-1))
    (had : Admissible γ φ a M θ k) (hw : WindowBounds γ φ a f g lo hi M L k)
    (hbuild : ScheduledAt U ω γ φ a M L k K (Ω a f g (factors z)) C₀)
    {ε : ℝ} (hε : 0 < ε) : OperatorExample hA hn γ φ ε := by
  have hpick := select_prescribed_at hU hA hrel hγ hw hz
  obtain ⟨α,C,β,E,D,hα,hC,hβ₀,hβ,hE,hpre⟩ := hbuild
  have hf := Stage.Family.of_admissible hz.grows had
  have ht := hf.total_tendsto.const_mul D
  rw [mul_zero] at ht
  have he := ht.div_const (β^2)
  rw [zero_div] at he
  obtain ⟨R,hmake,hready,hδ,hcost,hsmall,hR,c,hc,hwin⟩ :=
    (hpre.and_eventually ((hf.ready hα K).and
      ((ht.eventually_le_const (half_pos hE)).and ((he.eventually_le_const hε).and
      ((Narrow.envelope_budget hf hα (3*C) β hE).and hpick))))).exists
  obtain ⟨N,hN⟩ := hwin (fun i => freq R a i.1)
  obtain ⟨d,hd,B,ℓ,hℓ,P,C₁,hC₁,μ,hμ,hprep⟩ :=
    hmake hready c (fun i => (hc i).2) N hN
  have hC' : 0 ≤ 3*C := by positivity
  have hp := zero_lt_one.trans_le hR
  refine OperatorExample.mono ?_ hcost
  exact N.example_of_prefixes hβ hd hA hn hU hβ₀ hE hδ hφ hfin hR hz.grows
    hM hμ hC₁ hk hshift hN.cap (Narrow.floorAt_tendsto hp hz.grows hz.lower hz.low C₀)
    (N.active_floor hz hp (fun i => (hc i).2)) hℓ
    (Kirchhoff.Unified.Join.envelope_nn hC' α (Waits.short γ R a M))
    (fun i => by simp only [Kirchhoff.Unified.Join.envelope,mul_assoc,le_refl])
    (N.envelope_moments hready.toSchedule hα hC' hN.cap) hsmall P hprep

theorem example_of_schedule {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}
    (hA : IsSelfAdjoint A) (hn : Nonnegative A) (hU : Represents A U ω)
    (hrel : Kirchhoff.Weights.RelativelyDense (Kirchhoff.Weights.frequencySpectrum A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hz : Chosen F a f g lo hi K z)
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hshift : M ≤ a ^ (k-1))
    (had : Admissible γ φ a M θ k) (hw : WindowBounds γ φ a f g lo hi M L k)
    (hbuild : ScheduledConstruction U ω γ φ a M L k K (Ω a f g (factors z)))
    {ε : ℝ} (hε : 0 < ε) : OperatorExample hA hn γ φ ε := by
  obtain ⟨C,hC,hcover⟩ := hrel
  exact example_of_schedule_at hA hn hU hcover hγ hφ hfin hz hM hk hshift had hw
    (hbuild C hC) hε

end Damping.Spectral
