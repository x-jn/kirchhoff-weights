module

public import Unified.PacketArcFeedback

@[expose] public section

/-!
# From a frozen packet family to four scalar trajectories

The nominal flights have the same constant offset. The actual
flights have the same spectral errors and passive inputs. Their
coefficient is allowed to evolve throughout the whole window.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc.StoppedSignal

open Set Damping.Arcs

variable {ι : Type*} {A : Finset ι} {H T τ u σ m ε D : ℝ} {l : A} {ρ d η : ι → ℝ}

structure FourSignals (a b : StoppedSignal A H T τ u σ m l ρ d)
    (c q : StoppedSignal A H T τ u σ m l η 0) (ε D : ℝ) : Prop where
  first : Aligned A T ε ρ d η 0 a.c c.c a.x a.v c.x c.v
  second : Aligned A T ε ρ d η 0 b.c q.c b.x b.v q.x q.v
  initial : Entry ε D (a.state 0) (b.state 0) (c.state 0) (q.state 0)
  fixed : a.remainderBound b ε
  flat : ∀ t ∈ Icc 0 T, c.offset t = q.offset t
  small : signalSize H T * ε ≤ 1/2

variable {a b : StoppedSignal A H T τ u σ m l ρ d}
  {c q : StoppedSignal A H T τ u σ m l η 0}

namespace FourSignals

theorem actual (p : FourSignals a b c q ε D) :
    Aligned A T D ρ d ρ d a.c b.c a.x a.v b.x b.v :=
  p.fixed.aligned p.small ((norm_nonneg _).trans p.initial.gap) p.initial.gap

theorem ideal (p : FourSignals a b c q ε D) :
    Aligned A T D η 0 η 0 c.c q.c c.x c.v q.x q.v := by
  have hd := (norm_nonneg _).trans p.initial.gap'
  exact aligned_same hd p.initial.gap' fun t ht => by rw [p.flat t ht,sub_self,abs_zero]; exact hd


theorem box (p : FourSignals a b c q ε D) :
    Box (traceBound H T) T (signalSize H T * ε) (signalSize H T * D)
      (onSet A ρ) (onSet A d) (onSet A η) a.field b.field c.field q.field
      a.state b.state c.state q.state := by
  obtain ⟨h₁,h₂,_⟩ := signalSize_bounds a.control.pos.le a.control.time
  have he := p.first.nonneg
  have hd := p.actual.nonneg
  have hE := le_mul_of_one_le_left he h₁
  have hD := le_mul_of_one_le_left hd h₁
  refine ⟨⟨he.trans hE,hd.trans hD,?_,?_,?_,?_⟩,
    a.trace,b.trace,c.trace,q.trace,fun j => (p.first.freq _ j.property).trans hE,?_,
    p.initial.fit.trans hE,p.initial.fit'.trans hE,
    p.initial.gap.trans hD,p.initial.gap'.trans hD,
    p.initial.mixed.trans (mul_le_mul hE hD hd (he.trans hE))⟩
  · intro t ht
    rw [a.agree ht,c.agree ht]
    exact (p.first.coeff a.active c.active ht).trans (mul_le_mul_of_nonneg_right h₂ he)
  · intro t ht
    rw [b.agree ht,q.agree ht]
    exact (p.second.coeff b.active q.active ht).trans (mul_le_mul_of_nonneg_right h₂ he)
  · intro t ht
    rw [a.agree ht,b.agree ht]
    exact (p.actual.coeff a.active b.active ht).trans (mul_le_mul_of_nonneg_right h₂ hd)
  · intro t ht
    rw [c.agree ht,q.agree ht]
    exact (p.ideal.coeff c.active q.active ht).trans (mul_le_mul_of_nonneg_right h₂ hd)
  intro j
  simpa only [Pi.zero_apply,sub_zero,onSet] using (p.first.drag _ j.property).trans hE

theorem arrivals (a b : StoppedSignal A H T τ u σ m l ρ d)
    (c q : StoppedSignal A H T τ u σ m l η 0) :
    Arrivals T τ u σ m l (onSet A ρ) (onSet A η) a.state b.state c.state q.state
      a.finish b.finish c.finish q.finish :=
  ⟨a.hit,b.hit,c.hit,q.hit⟩

end FourSignals
end Kirchhoff.Unified.Arc.StoppedSignal
