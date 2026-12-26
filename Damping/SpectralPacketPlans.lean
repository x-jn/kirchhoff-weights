module

public import Damping.SpectralPacketAllocate
public import Damping.SpectralPacketCentral

@[expose] public section

/-!
# Operator construction with a fixed family of packet plans

First choose the shared marker bound and its transfer constant. The
small rate, large band width, finite period, array and control
constants follow in that order. The frequency threshold can depend
on all these choices and on the fixed waiting family.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

open MeasureTheory
variable {Y V : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}

/-- Only the finite packet step occurs here. All extra smallness and
largeness conditions can be imposed at the indicated stages. -/
def PacketPlans (U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (γ φ : ℝ → ℝ) : Prop :=
  ∀ s : Certified γ φ, s.Available → ∀ c : ClockBounds s, ∃ Z₀ : ℝ → ℝ → ℝ,
    ∀ b : BandBounds c, Z₀ b.Y b.N ≤ b.Z →
      ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ᶠ K : ℕ in atTop, ∀ᶠ p : ℕ in atTop, ∀ [_hp : NeZero p],
        ∀ z : Param p, BandChoice b μ K z →
          ∃ req : PacketDemand, ∀ u : Plan b μ K z, u.Rates req → u.Realizes U ω

theorem PacketPlans.select (h : PacketPlans U ω γ φ) (s : Certified γ φ)
    (hs : s.Available) :
    ∃ K p : ℕ, ∃ _hp : NeZero p, ∃ z : Param p,
      Chosen (piecesOf s.P) s.a 1 (18/5) s.lo s.hi K z ∧
      ScheduledAt U ω γ φ s.a s.A s.L s.k K (Ω s.a 1 (18/5) (factors z)) (1/4) := by
  obtain ⟨c⟩ := s.clock_bounds
  obtain ⟨Z₀,hZ⟩ := h s hs c
  obtain ⟨b,hb⟩ := band_bounds_above c Z₀
  obtain ⟨μ,hμ,hμ'⟩ := ((b.choices hs).and (hZ b hb)).exists
  obtain ⟨K,hK,hK'⟩ := (hμ.and hμ').exists
  obtain ⟨p,hp,hp'⟩ := ((eventually_gt_atTop (2*K+6)).and hK').exists
  let _ : NeZero p := ⟨(by omega)⟩
  obtain ⟨z,hz⟩ := hK p hp
  obtain ⟨req,hreal⟩ := hp' z hz
  obtain ⟨u,hu,hw⟩ := hz.allocate_packet req
  exact ⟨K,p,inferInstance,z,hz.chosen.chosen,
    ((hreal u hu).central hw).scheduled s.grows s.cap s.schedule⟩

end Damping.Clusters.Certified

namespace Damping.Spectral

open Set MeasureTheory Filter Damping.Clusters Damping.Clusters.Certified

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ}

set_option maxRecDepth 4096 in
theorem example_of_plans {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}
    (hA : IsSelfAdjoint A) (hn : Nonnegative A) (hU : Represents A U ω)
    (hrel : Dilation.SmallCover A)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (h : PacketPlans U ω γ φ) {ε : ℝ} (hε : 0 < ε) :
    OperatorExample hA hn γ φ ε := by
  obtain ⟨s,hs⟩ := Certified.exists_available hγ hφ hfin
  obtain ⟨K,p,hp,z,hz,hmake⟩ := h.select s hs
  exact example_of_schedule_at hA hn hU hrel hγ hφ hfin hz s.cap s.offset s.shift
    s.schedule s.windows hmake hε

/-- The canonical direct sum is constructed from the original graph.
The only remaining hypothesis is a construction on finite families of packets. -/
theorem operator_of_plans (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : Kirchhoff.Weights.RelativelyDense (Kirchhoff.Weights.frequencySpectrum A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤)
    (h : ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y)
      (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ), Represents A U ω →
      ∀ b : ℝ, 0 < b → b ≤ 1 → RegularDamping (Dilation.drag b γ) →
        Weight (Dilation.test b φ) → Converges (Dilation.drag b γ) (Dilation.test b φ) →
        PacketPlans U (fun y => b * ω y) (Dilation.drag b γ) (Dilation.test b φ)) :
    ∀ ε : ℝ, 0 < ε → OperatorExample hA hn γ φ ε := by
  intro ε hε
  apply normalize_example hA hn hrel hγ hφ hfin
  intro Y inst ν U ω hU b hb hb' B hV hB hm hcover hg hw hi
  exact example_of_plans hB hm hV hcover hg hw hi (h Y ν U ω hU b hb hb' hg hw hi) hε

end Damping.Spectral

