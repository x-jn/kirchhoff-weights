module

public import Damping.SpectralCertifiedReady
public import Damping.SpectralCertifiedDynamics
public import Damping.SpectralTesting

@[expose] public section

/-!
# The finite packet problem at a certified choice

The measured bound precedes the rate and the transfer width. The
choice of a single array then precedes every clock threshold. Each
physical reading in a spectral window is eligible, with the same
rounding and shear bounds over the entire countable alphabet.
-/

noncomputable section
namespace Damping.Clusters

open Set MeasureTheory Filter Topology
open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Unified Kirchhoff.Unified.Select
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Damping.Waits (freq ups short long tail)

variable {Y H : Type*} [MeasurableSpace Y] {ν₀ : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {γ φ : ℝ → ℝ} {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν₀} {ω : Y → ℝ}
    {s : Certified γ φ} {N Z ρ μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

/-- Only the finite continuation is required at this stage. -/
def RunAt (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν₀) (ω : Y → ℝ)
    (s : Certified γ φ) (μ : ℝ) (K : ℕ) (z : Param p) (t T R : ℝ) (hT : 0 ≤ T) : Prop :=
  let V := ups γ R s.a s.A
  let S := short γ R s.a s.A
  let W := long γ φ (tail γ φ) R s.a s.A s.k
  ∀ hs : Stage.Ready s.a R (μ/4) V S W K,
    (max s.A s.L * Stage.total s.a R V W)^2 ≤ (2*1)⁻¹ →
    ∀ c : Label → ℝ, ∀ F : Narrow Label U ω γ c (fun i => freq R s.a i.1),
    F.Readings φ s.a R s.A s.L s.k →
    (∀ d : Label → ℝ, (∀ i, d i ∈ F.windows.cell i) →
      (∀ i, |d i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) ∧
      Sparse.FrequencyBox s.a R (1/2000) s.A s.L (max (1/2000:ℝ)⁻¹ (s.A^2))
        d γ V S W) →
    CentralFamily (width K) t (1001/2000) (μ/4) hs.toSchedule F
      (show (0:ℝ) < 1/2000 by norm_num) (by norm_num) hT

def PacketSelection (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν₀) (ω : Y → ℝ)
    (s : Certified γ φ) (Z N μ : ℝ) (K : ℕ) (z : Param p) : Prop :=
  ∀ b : Levels, Supports (itinerary s.P (factors z)) K (models s.X) (targetModels s.X)
    (1/2000,1001/2000) s.a 1 (18/5) (factors z) b →
  ∃ θ σ : ℝ, 0 < θ ∧ 0 < σ ∧
    ∀ δ ν : ℝ, 0 < δ → 0 < ν → ν ≤ σ →
    ∃ (B A : ℝ) (q : Stage.Passive.Constants) (t T : ℝ), 0 ≤ B ∧ 0 ≤ A ∧ 0 < t ∧
    ∃ hT : 0 ≤ T, ∃ᶠ R : ℝ in atTop, s.KnownAt Z N μ K z b θ δ ν B A q R →
      RunAt U ω s μ K z t T R hT

theorem PacketSelection.central (h : PacketSelection U ω s Z N μ K z)
    (hz : s.Selected μ K z)
    (hμ : 0 < μ) (hme : Measured s.m s.a 1 (18/5) s.δ N)
    (hZ : Real.exp 1 ≤ Z) (hN : s.a ≤ N) (hNZ : N^2 ≤ Z)
    (hK : s.Width Z ρ μ K) :
    CentralAt U ω γ φ s.a s.A s.L s.k K (Ω s.a 1 (18/5) (factors z)) (1/4) := by
  obtain ⟨b,hb,hr⟩ := hz.known hμ hme hZ hN hNZ hK
  obtain ⟨θ,σ,hθ,hσ,hh⟩ := h b hb
  obtain ⟨δ,ν,hδ,hν,hl,hh'⟩ := hr θ σ hθ hσ
  obtain ⟨B,A,q,t,T,hB,hA,ht,hT,hc⟩ := hh δ ν hδ hν hl
  have hs := shear_eventually (Stage.Family.of_admissible s.grows s.schedule) (max s.A s.L)
    zero_lt_one
  refine ⟨μ/4,1/2000,1001/2000,t,T,width K,by positivity,by norm_num,by norm_num,
    by norm_num,ht,hT,?_⟩
  refine (hc.and_eventually ((hh' B A q hB hA).and hs)).mono ?_
  intro R hR S W V r hready c hnear F hF
  refine hR.1 hR.2.1 hready hR.2.2 c F hF ?_
  intro d hd
  exact ⟨fun i => (F.rounded hready.growth.le hready.scale hnear hd i).trans
    (by norm_num),hF.frequency_box hd (by norm_num) (by norm_num)⟩

def PacketMatching (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν₀) (ω : Y → ℝ) (γ φ : ℝ → ℝ) : Prop :=
  ∀ s : Certified γ φ, s.Available →
    ∃ᶠ N : ℝ in atTop, s.a ≤ N → Measured s.m s.a 1 (18/5) s.δ N →
    ∃ᶠ μ in 𝓝[>] (0:ℝ), 0 < μ → μ < s.δ →
    ∃ Z ρ : ℝ, Real.exp 1 ≤ Z ∧ N^2 ≤ Z ∧
    ∃ᶠ K : ℕ in atTop, s.Width Z ρ μ K →
    ∃ p : ℕ, ∃ _hp : NeZero p, 2*K+6 < p ∧
    ∀ z : Param p, s.Selected μ K z → PacketSelection U ω s Z N μ K z

theorem PacketMatching.dynamics (h : PacketMatching U ω γ φ) : FiniteDynamics U ω γ φ := by
  intro s hs
  obtain ⟨N,huse,hN,hme⟩ := ((h s hs).and_eventually s.measured).exists
  refine (huse hN hme).mono ?_
  intro μ hμ' hμ hδ
  obtain ⟨Z,ρ,hZ,hNZ,hK⟩ := hμ' hμ hδ
  refine ⟨Z,ρ,(Real.exp_pos 1).trans_le hZ,hK.mono ?_⟩
  intro K hK' hw
  obtain ⟨p,hp,hle,hz⟩ := hK' hw
  exact ⟨p,hp,hle,fun z hs => (hz z hs).central hs hμ hme hZ hN hNZ hw⟩

end Damping.Clusters

