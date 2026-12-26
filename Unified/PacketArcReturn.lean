module

public import Unified.PacketArcBox

@[expose] public section

/-!
# Mixed estimate at independently varying stopping times

The same constant controls the difference of the measured pairs
and of the returning transfer matrices. In particular the estimate
on an exterior column is independent of the size of the column input.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc.StoppedSignal

open Set Damping.Arcs
open Weights.Inverse (Observed Transfer)
open Cascade.UniformInverse (Space)

variable {ι : Type*} {A : Finset ι} {H T τ u σ m ε D : ℝ} {l : A} {ρ d η : ι → ℝ}
  {a b : StoppedSignal A H T τ u σ m l ρ d}
  {c q : StoppedSignal A H T τ u σ m l η 0}

def signalTol (H T m : ℝ) :=
  relax (traceBound H T) T + traceLip (traceBound H T) T / m

def mixedSize (H T m : ℝ) :=
  feedbackMix (traceBound H T) T * signalTol H T m * signalSize H T

def signalLimit (H T m : ℝ) := stopTol (traceBound H T) T * mixedSize H T m

def signalRate (H T m : ℝ) :=
  stopCost (traceBound H T) T m * mixedSize H T m * (relax (traceBound H T) T * signalSize H T)

theorem signalTol_bounds (hH : 0 ≤ H) (hT : 0 ≤ T) (hm : 0 < m) :
    relax (traceBound H T) T ≤ signalTol H T m ∧
    traceLip (traceBound H T) T ≤ signalTol H T m * m := by
  have hh := hH.trans (traceBound_ge hH T)
  exact ⟨le_add_of_nonneg_right (div_nonneg (traceLip_nonneg hh hT) hm.le),
    (div_le_iff₀ hm).mp (le_add_of_nonneg_left (zero_le_one.trans (relax_ge hh hT)))⟩

theorem signalRate_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hm : 0 < m) :
    0 ≤ signalRate H T m := by
  have hh := hH.trans (traceBound_ge hH T)
  have h₁ := zero_le_one.trans (signalSize_bounds hH hT).1
  have h₂ := zero_le_one.trans (relax_ge hh hT)
  have h₃ := h₂.trans (signalTol_bounds hH hT hm).1
  have h₄ := zero_le_one.trans (feedbackMix_ge hh T)
  have h₅ := stopCost_nonneg hh hm T
  unfold signalRate mixedSize
  positivity


namespace FourSignals

theorem fit (p : FourSignals a b c q ε D) (hs : signalLimit H T m * ε ≤ m/2) :
    Fit (traceBound H T) T (signalSize H T * ε) (signalSize H T * D)
      (signalTol H T m * (signalSize H T * ε)) (relax (traceBound H T) T * (signalSize H T * D))
      m a.field b.field c.field q.field a.state b.state c.state q.state := by
  have hH := a.control.pos.le
  have hT := a.control.time
  have hm := a.hit.margin
  have hr := relax_ge (hH.trans (traceBound_ge hH T)) hT
  have he := p.box.scalar.small
  have hd := p.box.scalar.change
  obtain ⟨h₁,h₂⟩ := signalTol_bounds hH hT hm
  refine ⟨mul_le_mul_of_nonneg_right h₁ he,le_rfl,?_,by simpa using a.active.card,?_,
    by simpa only [signalLimit,mixedSize,mul_assoc] using hs⟩
  · rw [mul_right_comm _ _ m]
    exact mul_le_mul_of_nonneg_right h₂ he
  intro t ht
  rw [a.agree ht,b.agree ht,c.agree ht,q.agree ht]
  simp only [state,sample_coeff]
  change |a.offset t - b.offset t - (c.offset t - q.offset t)| ≤ _
  rw [p.flat t ht,sub_self,sub_zero]
  have hE := le_mul_of_one_le_left he (hr.trans h₁)
  have hD := (le_mul_of_one_le_left p.actual.nonneg (signalSize_bounds hH hT).1).trans
    (le_mul_of_one_le_left hd hr)
  exact (aligned_offset p.fixed p.actual t ht).trans (mul_le_mul hE hD p.actual.nonneg
    (he.trans hE))

private theorem rate_eq (H T m ε D : ℝ) :
    stopCost (traceBound H T) T m *
      (feedbackMix (traceBound H T) T * (signalTol H T m * (signalSize H T * ε))) *
      (relax (traceBound H T) T * (signalSize H T * D)) =
    signalRate H T m * ε * D := by
  unfold signalRate mixedSize
  ac_rfl

theorem output (p : FourSignals a b c q ε D) (hs : signalLimit H T m * ε ≤ m/2) :
    ‖a.state a.finish - b.state b.finish - (c.state c.finish - q.state q.finish)‖ ≤
      signalRate H T m * ε * D :=
  (p.box.stopped (arrivals a b c q) (p.fit hs)).2.trans_eq (rate_eq H T m ε D)


theorem operator (p : FourSignals a b c q ε D) (hs : signalLimit H T m * ε ≤ m/2) (j : A) :
    ‖a.matrix j - b.matrix j - (c.matrix j - q.matrix j)‖ ≤ signalRate H T m * ε * D := by
  have hw := p.box.external (arrivals a b c q) (p.fit hs)
    a.control b.control c.control q.control a.continuous b.continuous c.continuous q.continuous
    (a.active.freq _ j.property) (c.active.freq _ j.property)
    (a.drag j) (a.active.damp _ j.property) (a.active.drag _ j.property)
    (p.box.freq j) (p.box.damp j)
  simpa only [matrix,Pi.zero_apply,zero_div] using hw.trans_eq (rate_eq H T m ε D)

variable {J : Type*} [Fintype J] {F : Space J → Space J} {M : J → Space J → Transfer}
  {x y : Space J} {α ω : J → A} {s : J → ℝ} {δ : ℝ}

theorem observed (p : FourSignals a b c q ε D) (hs : signalLimit H T m * ε ≤ m/2)
    (hc : signalRate H T m * ε * D ≤ δ * ‖y-x‖)
    (he : operatorFactor H T * (alignFactor H T m * ε) ≤ δ)
    (hx : b.receives α x) (hy : a.receives α y)
    (hi : ∀ j, s j < 1 → α j = ω j)
    (hF : F x = q.reads ω) (hF' : F y = c.reads ω)
    (hM : ∀ j, s j < 1 → M j x = q.matrix (α j))
    (hM' : ∀ j, s j < 1 → M j y = c.matrix (α j)) :
    Observed F M s x y (b.reads ω) (a.reads ω) δ := by
  constructor
  · rw [hF,hF']
    simp only [reads,readSlots_sub]
    exact (readSlots_le ω _).trans ((p.output hs).trans hc)
  intro j hj
  rw [hM j hj,hM' j hj]
  exact ⟨_,_,reads_matrix hx (hi j hj),reads_matrix hy (hi j hj),
    ((aligned_close (a := a) (b := c) p.first).operator (α j)).trans he,
    (p.operator hs (α j)).trans hc⟩

end FourSignals
end Kirchhoff.Unified.Arc.StoppedSignal
