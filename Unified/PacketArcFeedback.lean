module

public import Unified.PacketArcStop

@[expose] public section

/-!
# Closing the Lipschitz estimate with the active feedback

Maximizing the offset difference on the compact flight window avoids
a circular estimate. Its coefficient is small uniformly in the size
of the passive support. No normalization by the input gap is required.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc.StoppedSignal

open Set Damping.Arcs

variable {ι : Type*} {A : Finset ι} {H T τ u σ m ε D P : ℝ}
  {l : A} {ρ d : ι → ℝ} {a b : StoppedSignal A H T τ u σ m l ρ d}

def remainderBound (a b : StoppedSignal A H T τ u σ m l ρ d) (ε : ℝ) : Prop :=
  ∀ P, (∀ t ∈ Icc 0 T, |a.c t - b.c t| ≤ P) →
    (∀ j ∈ A, ∀ t ∈ Icc 0 T,
        amp (a.x j t - b.x j t) (a.v j t - b.v j t) ≤ P) →
    ∀ t ∈ Icc 0 T, |a.offset t - b.offset t| ≤ ε * P

def signalSize (H T : ℝ) := 1 + activeCoeff H T + activePair H T

theorem signalSize_bounds (hH : 0 ≤ H) (hT : 0 ≤ T) :
    1 ≤ signalSize H T ∧ activeCoeff H T ≤ signalSize H T ∧ activePair H T ≤ signalSize H T := by
  have := activeCoeff_nonneg hH hT
  have := activePair_nonneg hH hT
  unfold signalSize
  exact ⟨by linarith,by linarith,by linarith⟩

theorem continuous_offset (a : StoppedSignal A H T τ u σ m l ρ d) :
    ContinuousOn a.offset (Icc 0 T) := by
  refine a.active.control.continuousOn.sub (continuousOn_finsetSum A ?_)
  intro j hj t ht
  exact (a.active.solves _ hj t ht).1.continuousWithinAt.pow 2

theorem aligned_same (hD : 0 ≤ D) (h : ‖a.state 0 - b.state 0‖ ≤ D)
    (hr : ∀ t ∈ Icc 0 T, |a.offset t - b.offset t| ≤ D) :
    Aligned A T D ρ d ρ d a.c b.c a.x a.v b.x b.v :=
  ⟨hD,fun _ _ => by simpa using hD,fun _ _ => by simpa using hD,sample_deviation h,hr⟩

theorem aligned_offset (h : a.remainderBound b ε)
    (p : Aligned A T D ρ d ρ d a.c b.c a.x a.v b.x b.v) :
    ∀ t ∈ Icc 0 T, |a.offset t - b.offset t| ≤ signalSize H T * ε * D := by
  obtain ⟨_,hc,hp⟩ := signalSize_bounds a.control.pos.le a.control.time
  have hd := p.nonneg
  have h₁ := mul_le_mul_of_nonneg_right hc hd
  have h₂ := mul_le_mul_of_nonneg_right hp hd
  intro t ht
  exact (h (signalSize H T * D)
    (fun _ hu => (p.coeff a.active b.active hu).trans h₁)
    (fun _ hj _ hu => (p.pair a.active b.active hj hu).trans h₂) t ht).trans_eq
      (by ring)


theorem remainderBound.aligned (h : a.remainderBound b ε)
    (hs : signalSize H T * ε ≤ 1/2)
    (hD : 0 ≤ D) (hd : ‖a.state 0 - b.state 0‖ ≤ D) :
    Aligned A T D ρ d ρ d a.c b.c a.x a.v b.x b.v := by
  have hc := (a.continuous_offset.sub b.continuous_offset).abs
  obtain ⟨s,hs',hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_,a.hit.mem⟩ hc
  let M := |a.offset s - b.offset s|
  have hM : 0 ≤ M := abs_nonneg _
  have hDM : D ≤ D + M := le_add_of_nonneg_right hM
  have hd' := hD.trans hDM
  have hm (t) (ht : t ∈ Icc 0 T) : |a.offset t - b.offset t| ≤ M := hmax ht
  have p := aligned_same hd' (hd.trans hDM) (fun t ht => (hm t ht).trans
    (le_add_of_nonneg_left hD))
  have hi : M ≤ 1/2 * (D+M) :=
    (aligned_offset h p s hs').trans (mul_le_mul_of_nonneg_right hs hd')
  have hh : M ≤ D := by linarith only [hi]
  exact aligned_same hD hd (fun t ht => (hm t ht).trans hh)

theorem remainderBound.mono (h : a.remainderBound b ε) (hp : ε ≤ P) :
    a.remainderBound b P := by
  intro q hc ha t ht
  exact (h q hc ha t ht).trans (mul_le_mul_of_nonneg_right hp ((abs_nonneg _).trans (hc t ht)))

end Kirchhoff.Unified.Arc.StoppedSignal
