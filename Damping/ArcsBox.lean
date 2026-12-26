module

public import Damping.ArcsSample
public import Damping.ArcsSweep

@[expose] public section

/-!
# Four trajectories from initial and coefficient comparisons

The input bounds concern initial data and scalar coefficients only.
All equal-time comparisons of the states and their time derivatives
are consequences of the equations.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Gevrey.ArcStability (slope remainder)

def relax (H T : ℝ) := 1 + traceLip H T
def feedbackMix (H T : ℝ) := 6 * H * mixGain H T + 7

/-- Two actual coefficients and two ideal coefficients. ε measures an
actual-to-ideal error and P measures a perturbation of the input. -/
structure ScalarBox (T ε P : ℝ) (a b c q : ℝ → ℝ) : Prop where
  small : 0 ≤ ε
  change : 0 ≤ P
  first : ∀ u ∈ Icc 0 T, |a u - c u| ≤ ε
  second : ∀ u ∈ Icc 0 T, |b u - q u| ≤ ε
  actual : ∀ u ∈ Icc 0 T, |a u - b u| ≤ P
  ideal : ∀ u ∈ Icc 0 T, |c u - q u| ≤ P

variable {ι : Type*} [Fintype ι]

structure Box (H T ε P : ℝ) (ρ d η : ι → ℝ) (a b c q : ℝ → ℝ)
    (f g y j : ℝ → Modal.State ι) : Prop where
  scalar : ScalarBox T ε P a b c q
  first : Trace H T ρ d a f
  second : Trace H T ρ d b g
  ideal : Trace H T η 0 c y
  ideal' : Trace H T η 0 q j
  freq : ∀ i, |ρ i - η i| ≤ ε
  damp : ∀ i, |d i| ≤ ε
  fit : ‖f 0 - y 0‖ ≤ ε
  fit' : ‖g 0 - j 0‖ ≤ ε
  actual_gap : ‖f 0 - g 0‖ ≤ P
  ideal_gap : ‖y 0 - j 0‖ ≤ P
  mixed : ‖f 0 - g 0 - (y 0 - j 0)‖ ≤ ε * P

variable {H T ε P E D t : ℝ} {ρ d η : ι → ℝ} {a b c q : ℝ → ℝ}
  {f g y j : ℝ → Modal.State ι}

theorem relax_ge (hH : 0 ≤ H) (hT : 0 ≤ T) : 1 ≤ relax H T :=
  le_add_of_nonneg_right (traceLip_nonneg hH hT)

theorem feedbackMix_ge (hH : 0 ≤ H) (T : ℝ) : 1 ≤ feedbackMix H T := by
  have hG : 0 ≤ mixGain H T := abs_nonneg _
  unfold feedbackMix
  linarith only [mul_nonneg hH hG]

theorem Box.tol (h : Box H T ε P ρ d η a b c q f g y j)
    (hE : relax H T * ε ≤ E) : ε ≤ E :=
  (le_mul_of_one_le_left h.scalar.small
    (relax_ge h.first.control.pos.le h.first.control.time)).trans hE

theorem Box.gap (h : Box H T ε P ρ d η a b c q f g y j)
    (hD : relax H T * P ≤ D) : P ≤ D :=
  (le_mul_of_one_le_left h.scalar.change
    (relax_ge h.first.control.pos.le h.first.control.time)).trans hD

theorem Box.state (h : Box H T ε P ρ d η a b c q f g y j)
    (hE : relax H T * ε ≤ E) (ht : t ∈ Icc 0 T) : ‖f t - y t‖ ≤ E := by
  have hd : ∀ i, |d i - (0 : ι → ℝ) i| ≤ ε := by simpa using h.damp
  exact (h.first.diff h.ideal h.freq hd h.fit h.scalar.first ht).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      h.scalar.small).trans hE)


theorem Box.four (h : Box H T ε P ρ d η a b c q f g y j)
    (hE : relax H T * ε ≤ E) (hD : relax H T * P ≤ D) :
    Four H T E D ρ d η a b c q f g y j := by
  have hH := h.first.control.pos.le
  have hε := h.tol hE
  have hp := h.gap hD
  have hE₀ := h.scalar.small.trans hε
  have hD₀ := h.scalar.change.trans hp
  have hε' : traceLip H T * ε ≤ E :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      h.scalar.small).trans hE
  have hp' : traceLip H T * P ≤ D :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      h.scalar.change).trans hD
  refine ⟨hH, hE₀, hD₀, h.first.track, h.second.track, h.ideal.track, h.ideal'.track,
    h.first.freq, fun i => (h.freq i).trans hε, fun i => (h.damp i).trans hε,
    fun _ hu => h.first.control.abs hu, fun _ hu => h.ideal.control.abs hu, ?_,
    fun u hu => (h.scalar.actual u hu).trans hp, fun u hu => (h.scalar.ideal u hu).trans hp,
    h.ideal'.state, ?_, ?_, ?_, h.mixed.trans (mul_le_mul hε hp h.scalar.change hE₀)⟩
  · intro u hu
    exact ((h.scalar.first u hu).trans hε).trans
      (le_mul_of_one_le_left hE₀ (le_add_of_nonneg_left (by positivity)))
  · intro u hu
    exact (h.second.diff h.ideal' h.freq (by simpa using h.damp) h.fit'
      h.scalar.second hu).trans hε'
  · intro u hu
    exact (h.first.diff h.second (fun _ => by simpa using h.scalar.change)
      (fun _ => by simpa using h.scalar.change) h.actual_gap h.scalar.actual hu).trans hp'
  · intro u hu
    exact (h.ideal.diff h.ideal' (fun _ => by simpa using h.scalar.change)
      (fun _ => by simpa using h.scalar.change) h.ideal_gap h.scalar.ideal hu).trans hp'

/-- For a transfer column the scalar mixed estimate is inherited from
the active system. It need not be proved for the column independently. -/
theorem Box.column (h : Box H T ε P ρ d η a b c q f g y j)
    (hE : relax H T * ε ≤ E) (hD : relax H T * P ≤ D)
    (hm : ∀ u ∈ Icc 0 T, |a u - b u - (c u - q u)| ≤ E*D) :
    Sweep H T E D f g y j (velocity ρ d a f) (velocity η 0 c y) (velocity η 0 q j) := by
  have hh := h.four hE hD
  have hH := hh.hH
  have hE' := hh.small
  have hD' := hh.change
  have hmix (u) (hu : u ∈ Icc 0 T) :
      |a u - b u - (c u - q u)| ≤ 6 * H * ‖f u - g u - (y u - j u)‖ + 7 * E * D := by
    refine (hm u hu).trans ?_
    linarith only [mul_nonneg hE' hD', mul_nonneg hH (norm_nonneg (f u - g u - (y u - j u)))]
  exact hh.sweep h.first h.ideal h.ideal' (fun u hu => (h.scalar.first u hu).trans (h.tol hE))
    (fun _ hu => h.state hE hu) fun _ hu => (hh.estimate hmix hu).1


/-- First close the coefficient estimate with the active pairs alone.
The final tolerance is enlarged to accommodate transfer columns. -/
theorem Box.active (h : Box H T ε P ρ d η a b c q f g y j)
    (hE : relax H T * ε ≤ E) (hD : relax H T * P ≤ D)
    (hn : Fintype.card ι ≤ 3)
    (hx : ∀ u ∈ Icc 0 T, |(a u - Modal.coeff 0 (f u)) - (b u - Modal.coeff 0 (g u)) -
      ((c u - Modal.coeff 0 (y u)) - (q u - Modal.coeff 0 (j u)))| ≤ E*D) :
    (∀ u ∈ Icc 0 T, |a u - b u - (c u - q u)| ≤ feedbackMix H T * E * D) ∧
    Sweep H T (feedbackMix H T * E) D f g y j
      (velocity ρ d a f) (velocity η 0 c y) (velocity η 0 q j) := by
  have hh := h.four hE hD
  have hv (u) (hu : u ∈ Icc 0 T) := hh.active hn h.first.state h.second.state
    (fun _ hs => h.state hE hs) hx hu
  have hm (u) (hu : u ∈ Icc 0 T) :
      |a u - b u - (c u - q u)| ≤ feedbackMix H T * E * D :=
    (hv u hu).2.2.trans_eq (mul_assoc _ _ _).symm
  exact ⟨hm,h.column (hE.trans (le_mul_of_one_le_left hh.small
    (feedbackMix_ge hh.hH T))) hD hm⟩

end Damping.Arcs
