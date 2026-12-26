module

public import Unified.ArcObserved

@[expose] public section

/-!
# Stopped active oscillators driven by a common signal

A signal may be computed by integrating over probability packets,
or by summing the ideal active modes. Both inputs use the same
observation map. A comparison of the whole transfer controls an
exterior slot even when the input pair vanishes.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Set Damping.Arcs
open Weights.Inverse (Observed ObservedPair Transfer)
open Cascade.UniformInverse (Space)

variable {ι : Type*}

structure StoppedSignal (A : Finset ι) (H T τ u σ m : ℝ) (l : A) (ρ d : ι → ℝ) where
  x : ι → ℝ → ℝ
  v : ι → ℝ → ℝ
  c : ℝ → ℝ
  finish : ℝ
  active : Active A H T ρ d c x v
  hit : Hit T τ u σ m (ρ l.val) (x l.val) (v l.val) finish
  vanishes : ∀ j ∈ A, ρ j = 0 → d j = 0

namespace StoppedSignal

variable {A : Finset ι} {H T τ u σ m ε δ : ℝ} {l : A} {ρ d η e : ι → ℝ}
  (a : StoppedSignal A H T τ u σ m l ρ d)

def field (t : ℝ) := Damping.Arcs.extend T a.c t
def state := sample A a.x a.v
def offset (t : ℝ) := a.c t - mass A a.x t
def matrix (j : A) := Oop (d j.val / ρ j.val) a.field (ρ j.val) a.finish

theorem agree {t : ℝ} (ht : t ∈ Icc 0 T) : a.field t = a.c t := extend_eq _ ht

theorem control : Control H T a.field :=
  a.active.control.congr (fun _ hu => a.agree hu)

theorem continuous : Continuous a.field := a.active.control.continuous_extend

theorem trace : Trace (traceBound H T) T (onSet A ρ) (onSet A d) a.field a.state :=
  a.active.trace.extend

include a in
theorem drag (j : A) : d j.val = ρ j.val * (d j.val / ρ j.val) := by
  by_cases h : ρ j.val = 0
  · simp [a.vanishes _ j.property h,h]
  field_simp

theorem transfer (j : A) :
    (a.x j.val a.finish,a.v j.val a.finish) =
      a.matrix j (a.x j.val 0,a.v j.val 0) :=
  (a.trace.pair j).identify a.continuous (a.drag j) a.hit.mem

variable {a} {b : StoppedSignal A H T τ u σ m l η e}

structure Close (a : StoppedSignal A H T τ u σ m l ρ d)
    (b : StoppedSignal A H T τ u σ m l η e) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  rate : ∀ j ∈ A, |ρ j - η j| ≤ ε
  drag : ∀ j ∈ A, |d j - e j| ≤ ε
  initial : ∀ j ∈ A, deviation a.x a.v b.x b.v j ≤ ε
  field : ∀ t ∈ Icc 0 T, |a.c t - b.c t| ≤ ε
  duration : |a.finish-b.finish| ≤ ε


def operatorFactor (H T : ℝ) :=
  factor H T ^ 2 * T * (H+H+2) + (H * (1+H) + 2*H) * factor H T

def outputFactor (H T : ℝ) := factor H T + operatorFactor H T * H

def alignFactor (H T m : ℝ) := 1 + activeCoeff H T + activePair H T / m

theorem operatorFactor_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) : 0 ≤ operatorFactor H T := by
  have := factor_nonneg hH T
  unfold operatorFactor
  positivity

theorem outputFactor_ge (hH : 1 ≤ H) (hT : 0 ≤ T) :
    operatorFactor H T ≤ outputFactor H T := by
  have hh := zero_le_one.trans hH
  exact (le_mul_of_one_le_right (operatorFactor_nonneg hh hT) hH).trans
    (le_add_of_nonneg_left (factor_nonneg hh T))

theorem alignFactor_bounds (hH : 0 ≤ H) (hT : 0 ≤ T) (hm : 0 < m) :
    1 ≤ alignFactor H T m ∧ activeCoeff H T ≤ alignFactor H T m ∧
      activePair H T / m ≤ alignFactor H T m := by
  have := activeCoeff_nonneg hH hT
  have := div_nonneg (activePair_nonneg hH hT) hm.le
  unfold alignFactor
  exact ⟨by linarith, by linarith, by linarith⟩

theorem aligned_close (h : Aligned A T ε ρ d η e a.c b.c a.x a.v b.x b.v) :
    a.Close b (alignFactor H T m * ε) := by
  obtain ⟨h₁,h₂,h₃⟩ := alignFactor_bounds a.control.pos.le a.control.time a.hit.margin
  have hi := le_mul_of_one_le_left h.nonneg h₁
  exact ⟨h.nonneg.trans hi,fun j hj => (h.freq j hj).trans hi,
    fun j hj => (h.drag j hj).trans hi,fun j hj => (h.initial j hj).trans hi,
    fun _ ht => (h.coeff a.active b.active ht).trans (mul_le_mul_of_nonneg_right h₂ h.nonneg),
    (h.stop a.active b.active l.property a.hit b.hit).1.trans
      (mul_le_mul_of_nonneg_right h₃ h.nonneg)⟩

theorem Close.operator (h : a.Close b ε) (j : A) :
    ‖a.matrix j - b.matrix j‖ ≤ operatorFactor H T * ε := by
  have hH := a.control.pos.le
  have hT := a.control.time
  have hε := h.nonneg
  have hF := factor_nonneg hH T
  have hu := a.control.original_compare b.control a.continuous b.continuous
    (a.drag j) (b.drag j) (a.active.damp _ j.property) (b.active.damp _ j.property)
    hε (fun t ht => by rw [a.agree ht,b.agree ht]; exact h.field t ht) a.hit.mem b.hit.mem
  have he : |e j.val| ≤ H := by
    rw [abs_of_nonneg (b.active.damp _ j.property)]
    exact b.active.drag _ j.property
  have h₁ := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (a.active.freq _ j.property) hε)
    (mul_le_mul_of_nonneg_right (h.rate _ j.property) hH))
    (mul_le_mul_of_nonneg_left (h.drag _ j.property) zero_le_two)
  have h₂ := mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (b.active.freq _ j.property) (add_nonneg zero_le_one hH))
    (mul_le_mul_of_nonneg_left he zero_le_two)) hF
  exact hu.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (sq_nonneg _) hT)) (mul_le_mul h₂ h.duration (abs_nonneg _)
      (by positivity))).trans_eq (by unfold operatorFactor; ring))


theorem matrix_bound (a : StoppedSignal A H T τ u σ m l ρ d) (j : A) :
    ‖a.matrix j‖ ≤ factor H T :=
  a.control.original a.continuous a.hit.mem
    ((a.active.damp _ j.property).trans_eq (a.drag j))

theorem Close.output (h : a.Close b ε) (j : A) :
    ‖(a.x j.val a.finish,a.v j.val a.finish) - (b.x j.val b.finish,b.v j.val b.finish)‖ ≤
      outputFactor H T * ε := by
  let v := (a.x j.val 0,a.v j.val 0)
  let w := (b.x j.val 0,b.v j.val 0)
  have hH := a.control.pos.le
  have hT := a.control.time
  have hF := factor_nonneg hH T
  have hε := h.nonneg
  have hw : ‖w‖ ≤ H := b.active.initial _ j.property
  have hv : ‖v-w‖ ≤ ε := h.initial _ j.property
  have hu := ((a.matrix j).le_of_opNorm_le (a.matrix_bound j) (v-w)).trans
    (mul_le_mul_of_nonneg_left hv hF)
  have ht := ((a.matrix j - b.matrix j).le_of_opNorm_le (h.operator j) w).trans
    (mul_le_mul_of_nonneg_left hw (mul_nonneg (operatorFactor_nonneg hH hT) hε))
  rw [a.transfer,b.transfer]
  change ‖a.matrix j v - b.matrix j w‖ ≤ _
  rw [show a.matrix j v - b.matrix j w = a.matrix j (v-w) + (a.matrix j - b.matrix j) w
      by rw [map_sub,show (a.matrix j - b.matrix j) w = a.matrix j w - b.matrix j w from rfl]; abel]
  exact (norm_add_le ..).trans ((add_le_add hu ht).trans_eq (by unfold outputFactor; ring))

variable {J : Type*} {α ω : J → A} {s : J → ℝ} {y : Space J}

def reads (a : StoppedSignal A H T τ u σ m l ρ d) (ω : J → A) :=
  readSlots ω (a.state a.finish)

def receives (a : StoppedSignal A H T τ u σ m l ρ d) (α : J → A) (y : Space J) : Prop :=
  ∀ j, (a.x (α j).val 0,a.v (α j).val 0) = y j

theorem reads_matrix (p : a.receives α y) {j : J} (h : α j = ω j) :
    a.reads ω j = a.matrix (α j) (y j) := by
  rw [← p j,reads,readSlots,← h]
  exact a.transfer (α j)

theorem Close.observed (h : a.Close b ε) (hp : a.receives α y) (hq : b.receives α y)
    (hs : ∀ j, s j < 1 → α j = ω j) (hδ : outputFactor H T * ε ≤ δ) :
    ObservedPair s y (a.reads ω) (b.reads ω) δ := by
  refine ⟨fun j => (h.output (ω j)).trans hδ,?_⟩
  intro j hj
  exact ⟨_,_,reads_matrix hp (hs j hj),reads_matrix hq (hs j hj),
    (h.operator (α j)).trans ((mul_le_mul_of_nonneg_right
      (outputFactor_ge a.control.one a.control.time) h.nonneg).trans hδ)⟩

end StoppedSignal
end Kirchhoff.Unified.Arc
