module

public import Damping.UniquenessLoss
public import Damping.SpectralPacket

@[expose] public section

/-!
# From continuous profiles to spectral mass

Two routes are useful. A single cluster with a large centre and a
small error gives a direct lower bound. Alternatively, passive profile
bounds suffice to control the low projection of the entire series.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.SpectralTail

open Damping.Spectral Damping.Clusters

variable {H Y ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {r d : ℝ}

theorem packet_centre_mass (hω : Measurable ω)
    {X U V P : H} (hX : Multiplies F ω U X) (hP : ‖P‖ = 1)
    {l h a b : ℝ} (hlh : l ≤ h)
    {f g : C(↥(Icc l h), ℝ)}
    (hx : projection F ω hω (Icc l h) X =
      packetCLM F ω hω P hlh (ContinuousMap.const _ a + f))
    (hv : projection F ω hω (Icc l h) V =
      packetCLM F ω hω P hlh (ContinuousMap.const _ b + g))
    (hc : d ≤ a ^ 2 + b ^ 2) (he : ‖f‖ ^ 2 + ‖g‖ ^ 2 ≤ d / 4) :
    d / 4 ≤ ∫ y in ω ⁻¹' Icc l h, mass (fun z => ω z • F U z) (F V) y ∂ν := by
  refine active_mass_of_centre hω measurableSet_Icc hX hP hc ?_
  rw [hx, hv]
  exact (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (packetCLM_error F ω hω P hlh hP f a) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (packetCLM_error F ω hω P hlh hP g b) 2)).trans he

/-- The windows of localization may be smaller than the compact intervals
on which the profiles are defined. The majorant controls squared norms. -/
theorem low_bound_of_packets (hω : Measurable ω) {B : ι → Set ℝ}
    (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    {P : ι → H} (hP : ∀ i, ‖P i‖ = 1)
    (hloc : ∀ i, projection F ω hω (B i) (P i) = P i)
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {x v : ∀ i, C(↥(Icc (a i) (b i)), ℝ)} {X V : H} {ε : ι → ℝ}
    (hx : HasSum (fun i => packetCLM F ω hω (P i) (hab i) (x i)) X)
    (hv : HasSum (fun i => packetCLM F ω hω (P i) (hab i) (v i)) V)
    (hε : ∀ i, 0 ≤ ε i) (hs : Summable ε)
    (halt : ∀ i, B i ⊆ Ici r ∨ ‖x i‖ ^ 2 + ‖v i‖ ^ 2 ≤ ε i) :
    ‖projection F ω hω (Iio r) X‖ ^ 2 + ‖projection F ω hω (Iio r) V‖ ^ 2 ≤ ∑' i, ε i := by
  refine low_bound hω hB hd hx hv (fun i =>
    ⟨projection_packetCLM F ω hω (P i) (hab i) (hB i) (hloc i) _,
      projection_packetCLM F ω hω (P i) (hab i) (hB i) (hloc i) _⟩) hε hs ?_
  intro i
  refine (halt i).imp_right fun h => ?_
  have hb (f : C(↥(Icc (a i) (b i)), ℝ)) :
      ‖packetCLM F ω hω (P i) (hab i) f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [hP i, one_mul] using packetCLM_bound F ω hω (P i) (hab i) f
  exact (add_le_add (hb _) (hb _)).trans h

end Damping.SpectralTail
