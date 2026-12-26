module

public import Unified.ArcData
public import Damping.ArcsLocalMark

@[expose] public section

/-!
# Passive comparison at the parameter of the actual state

We first choose a radius for the motion of a marked chart and then
a smaller one for the actual inputs. Both choices are uniform over
the passive support. A ball of radius d₀ about the nominal parameter
may be prescribed in advance, for example inside the reference box.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs
open Set

structure Reserve (β E H T m ν u a K C δ ϵ d₀ : ℝ) : Prop where
  here : Uniform β E H T m ν u a K C δ
  there : Uniform β E H T m ν u a K C ϵ
  chart : K*((β+3)*δ) ≤ ϵ
  box : (β+3)*δ < d₀

variable {β E E' H T m ν u a K C δ ϵ d₀ : ℝ}

theorem reserve (T : ℝ) (hβ : 0 < β) (hβH : β < H) (hE : 0 ≤ E) (hEH : E < H)
    (hm : 0 < m) (hν : 0 < ν) (hu : 0 < u) (ha : 0 < a) (hK : 1 ≤ K) (hd : 0 < d₀) :
    ∃ C ≥ 1, ∃ ϵ > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ ∈ Ioc 0 δ₀,
      Reserve β E H T m ν u a K C δ ϵ d₀ := by
  obtain ⟨C,hC,ϵ,hϵ,h⟩ := uniform T hβH hE hEH hm hν hu ha hK
  have hk := zero_lt_one.trans_le hK
  have hb : 0 < β+3 := by positivity
  let δ₀ := min ϵ (min (ϵ/(K*(β+3))) (d₀/2/(β+3)))
  refine ⟨C,hC,ϵ,hϵ,δ₀,by unfold δ₀; positivity,?_⟩
  intro δ hδ
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp hδ.2
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₁
  refine ⟨h _ ⟨hδ.1,h₀⟩, h _ ⟨hϵ,le_rfl⟩, ?_, ?_⟩
  · rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ (mul_pos hk hb)).mp h₂
  · rw [mul_comm]
    exact ((le_div_iff₀ hb).mp h₃).trans_lt (half_lt_self hd)

variable {ι : Type*} [DecidableEq ι] {B A : Finset ι} {r σ τ κ t s S : ℝ}
  {W L ρ d η : ι → ℝ} {P Q f g x v y w Y U M N : ι → ℝ → ℝ}
  {i l : A} {z b z₀ z₁ : Modal.Mark.Chart ↥A}

theorem Uniform.local_mark (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (hz : ∀ j, j ≠ i → ‖z₀ j - b j‖ ≤ δ) :
    ∃ M N S₀, MarkedArc A H T σ m τ u κ ν (entryParameter B β E' P Q) η M N i l z₀ S₀ := by
  have hn : Near B A W P Q E E' r δ i z₀ b :=
    ⟨p.near.rate,p.near.energy,p.near.moment,hz⟩
  exact hn.mark p.band p.sign h.energy h.speed h.radius p.ref h.shift

theorem Reserve.inside (h : Reserve β E H T m ν u a K C δ ϵ d₀)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b) :
    entryParameter B β E' P Q ∈ Metric.ball (β,E) d₀ := by
  rw [Metric.mem_ball,dist_eq_norm]
  exact (p.near.parameter p.band.lower p.band.window.beta.le
    h.here.radius.one).trans_lt h.box

theorem Reserve.move (h : Reserve β E H T m ν u a K C δ ϵ d₀)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (hz : ∀ j, j ≠ i → ‖z₀ j - b j‖ ≤ K * ‖entryParameter B β E' P Q - (β,E)‖) :
    ∃ M N S₀, MarkedArc A H T σ m τ u κ ν (entryParameter B β E' P Q) η M N i l z₀ S₀ := by
  have hn := p.near.move p.band.lower p.band.window.beta.le h.here.radius.one
    h.here.mark h.chart hz
  exact hn.mark p.band p.sign h.there.energy h.there.speed h.there.radius p.ref h.there.shift

theorem Step.parameter
    (q : Step B A β E E' H T r σ τ u κ ν C W ρ d η P Q x v y w Y U i l z t s S) :
    Damping.Arcs.parameter (B ∪ A) B β x v 0 = entryParameter B β E' P Q :=
  q.stopped.parameter_eq q.energy

theorem Uniform.passive (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (q : Step B A β E E' H T r σ τ u κ ν C W ρ d η P Q x v y w Y U i l z t s S)
    {S₀ k D : ℝ}
    (h₀ : MarkedArc A H T σ m τ u κ ν (entryParameter B β E' P Q) η M N i l z₀ S₀)
    (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖z j - z₀ j‖ ≤ D)
    (hk : |k| ≤ 1) (hk₂ : 2*k^2 ≤ β) (R : ℝ) :
    ‖Rop k (curve (B ∪ A) β T x) R t -
      Rop 0 (curve A (entryParameter B β E' P Q).1 T M) R S₀‖ ≤
      C * |R| * (D+r) + C * |R*k| := by
  rw [← q.parameter] at h₀ ⊢
  exact h.passive_mark p q h₀.init h₀.arc h₀.energy h₀.hit hD hd hk hk₂ R

theorem Uniform.mark_transfer (h : Uniform β E H T m ν u a K C δ)
    {q q' : ℝ × ℝ}
    (h₀ : MarkedArc A H T σ m τ u κ ν q η x v i l z₀ t)
    (h₁ : MarkedArc A H T σ m τ u κ ν q' η y w i l z₁ s)
    (hn : A.card ≤ 3) (hσ : |σ| = 1)
    (hd : ∀ j, j ≠ i → ‖z₀ j - z₁ j‖ ≤ K * ‖q-q'‖) (R : ℝ) :
    ‖Rop 0 (curve A q.1 T x) R t - Rop 0 (curve A q'.1 T y) R s‖ ≤ C * |R| * ‖q-q'‖ :=
  (h₀.transfer h₁ hn h.speed hσ h.mark hd R).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.parameter (abs_nonneg _))
      (norm_nonneg _))

end Kirchhoff.Unified.Arc
