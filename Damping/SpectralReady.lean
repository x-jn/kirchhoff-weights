module

public import Damping.SpectralActive
public import Damping.SpectralEnvelope

@[expose] public section

/-!
# Common scale for spectral selection, active escape and passive tails

The cap, exponent, offset and entire schedule are fixed before the
lower scale is chosen. The loss coefficient and the passive envelope
may be any fixed constants. At that scale the same centres work for
all subsequently prescribed windows.
-/

noncomputable section
namespace Damping.Sparse
open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.Coupled Set Filter MeasureTheory
open Damping.Waits (freq criterion Admissible short long tail ups)
open Damping.Clusters Damping.SpectralTail
open Kirchhoff.Unified.Stage (Ready total)
open Kirchhoff.Unified.Join (envelope)

variable {p K : ℕ} [NeZero p] {a f g lo hi : ℝ} {σ : Type*}
    {F : Family σ} {z : Param p} {Y B : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    {U : B ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {L : B →ₗ.[ℝ] B} {γ φ : ℝ → ℝ}

theorem selected_ready (H : Chosen F a f g lo hi K z)
    (hU : Spectral.Represents L U ω) (hL : IsSelfAdjoint L)
    (hrel : Kirchhoff.Weights.RelativelyDense (Kirchhoff.Weights.frequencySpectrum L))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : criterion γ φ < ⊤) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1) ∧
      ∃ k : ℕ, 1 ≤ k ∧ A ≤ a ^ (k-1) ∧ Admissible γ φ a A θ k ∧
      ∃ C₀ > 0, ∀ α C β E D : ℝ, 0 < α → 0 ≤ C → 0 < E →
      ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀,
        let S := short γ R a A
        let W := long γ φ (tail γ φ) R a A k
        let V := ups γ R a A
        let b := envelope C α S
        let p₀ := Narrow.floorAt R a f lo C₀
        Ready a R α V S W K ∧
        D * total a R V W ≤ E / 2 ∧
        Tendsto p₀ atTop atTop ∧
        (∀ i, 0 ≤ b i) ∧ Summable b ∧
        2 * (∑' i, b i) ^ 2 ≤ retained E β / 2 ∧
        ∃ c : Label → ℝ,
          (∀ i, c i ∈ Kirchhoff.Weights.frequencySpectrum L ∧ 2 ≤ c i ∧
            |c i - R * Ω a f g (factors z) i| ≤ C₀) ∧
          ∀ r : Label → ℝ, ∃ N : Narrow Label U ω γ c r,
            (∀ i, N.windows.hi i ≤ A * freq R a i.1) ∧
            (∀ m i, i ∈ activeAt m → N.windows.hi i ≤ A * freq R a (m/4)) ∧
            (∀ m, ∀ i ∈ activeAt m, p₀ m ≤ N.windows.lo i) ∧
            ∀ q : ℕ, Summable (fun i => N.windows.hi i ^ q * b i) := by
  obtain ⟨A,hA,θ,hθ,hθ',hreg,k,hk,hshift,had,C₀,hC₀,hsel⟩ :=
    selected_narrow H hU hL hrel hγ hφ hfin
  refine ⟨A,hA,θ,hθ,hθ',hreg,k,hk,hshift,had,C₀,hC₀,?_⟩
  intro α C β E D hα hC hE
  have hf := Kirchhoff.Unified.Stage.Family.of_admissible H.grows had
  have ht := hf.total_tendsto.const_mul D
  rw [mul_zero] at ht
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (hsel.and ((hf.ready hα K).and
    ((ht.eventually_le_const (half_pos hE)).and (Narrow.envelope_budget hf hα C β hE))))
  refine ⟨R₀,(hR₀ R₀ le_rfl).1.1,?_⟩
  intro R hR S W V b p₀
  obtain ⟨⟨hR',c,hc,hwin⟩,hready,hD,hsmall⟩ := hR₀ R hR
  have hp := zero_lt_one.trans_le hR'
  have hsum : Summable b := by
    obtain ⟨N,hcap,_⟩ := hwin (fun _ => 0)
    simpa only [pow_zero,one_mul] using N.envelope_moments hready.toSchedule hα hC hcap 0
  refine ⟨hready,hD,Narrow.floorAt_tendsto hp H.grows H.lower H.low C₀,
    Kirchhoff.Unified.Join.envelope_nn hC α S,hsum,hsmall,c,hc,?_⟩
  intro r
  obtain ⟨N,hcap,hact⟩ := hwin r
  exact ⟨N,hcap,hact,N.active_floor H hp (fun i => (hc i).2.2),
    N.envelope_moments hready.toSchedule hα hC hcap⟩

end Damping.Sparse
