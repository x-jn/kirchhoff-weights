module

public import Damping.UniquenessScale
public import Damping.Terminal

@[expose] public section

/-!
# The terminal conditions for arbitrary power representatives

Uniqueness of the multiplier graph makes the choice of curves
irrelevant. The approach through the lifespan is a nonempty filter.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Damping.SpectralTail.OperatorBlowup

open Damping.Spectral

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {u v : ℝ → H} {T : ℝ}

theorem lifespan (h : OperatorBlowup F ω T u v) :
    0 < T ∧ (𝓝[Ico 0 T] T).NeBot ∧ 𝓝[Ico 0 T] T = 𝓝[<] T :=
  ⟨h.1, Damping.Terminal.left_filter h.1⟩

theorem no_limit (h : OperatorBlowup F ω T u v) {X : ℝ → H}
    (hX : ∀ t ∈ Ico 0 T, Multiplies F ω (u t) (X t)) (P Q : H) :
    ¬ (Tendsto X (𝓝[Ico 0 T] T) (𝓝 P) ∧ Tendsto v (𝓝[Ico 0 T] T) (𝓝 Q)) := by
  rw [h.lifespan.2.2]
  rintro ⟨hx,hv⟩
  obtain ⟨W,hW,hn⟩ := h.2.1
  refine hn P Q ⟨hx.congr' ?_, hv⟩
  filter_upwards [Ico_mem_nhdsLT h.1] with t ht
  exact unique_image (hX t ht) (hW t ht)

theorem divergence (h : OperatorBlowup F ω T u v)
    {b : ℝ} (hb : 0 < b) {U V : ℝ → H}
    (hU : ∀ t ∈ Ico 0 T, Multiplies F (fun y => (ω y) ^ (2 * (1 / 2 + b))) (u t) (U t))
    (hV : ∀ t ∈ Ico 0 T, Multiplies F (fun y => (ω y) ^ (2 * b)) (v t) (V t)) :
    Tendsto (fun t => ‖U t‖ ^ 2 + ‖V t‖ ^ 2) (𝓝[Ico 0 T] T) atTop := by
  rw [h.lifespan.2.2]
  obtain ⟨W,Z,hWZ,hl⟩ := h.2.2 b hb
  refine hl.congr' ?_
  filter_upwards [Ico_mem_nhdsLT h.1] with t ht
  rw [unique_image (hU t ht) (hWZ t ht).1, unique_image (hV t ht) (hWZ t ht).2]

end Damping.SpectralTail.OperatorBlowup
