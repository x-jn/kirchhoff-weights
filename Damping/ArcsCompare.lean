module

public import Damping.ArcsInput

@[expose] public section

/-!
# Transfers against a stopped undamped comparison

The diameter of the frequency set does not enter the reduced
comparison. A passive column is tested at an arbitrary frequency,
including labels outside the finite support of the actual arc.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Cascade.ShortArcs (state_le)

variable {ι : Type*}

structure Meeting (I A : Finset ι) (β b H T r : ℝ) (W ρ d η : ι → ℝ)
    (x v y w : ι → ℝ → ℝ) (l : ι) (τ u κ ν t s ε : ℝ) : Prop where
  actual : Bounded I β H T r W ρ d x v
  ideal : Bounded A b H T 0 0 η 0 y w
  subset : A ⊆ I
  card : A.card ≤ 3
  freq : ∀ i ∈ A, |ρ i| ≤ H
  member : l ∈ A
  hit : Hit T τ u κ ν (ρ l) (x l) (v l) t
  refHit : Hit T τ u κ ν (η l) (y l) (w l) s
  align : Aligned A T ε ρ d η 0 (stiffness I β x) (stiffness A b y) x v y w

def externalLip (H T ν : ℝ) :=
  factor H T ^ 2 * T * (H * activeCoeff H T + H + 2) +
    H * (1+H) * factor H T * (activePair H T / ν)

def passiveShift (H T ν : ℝ) :=
  8 * factor (2*H) T ^ 2 * T * activeCoeff H T +
    4 * (1+2*H) * factor (2*H) T * (activePair H T / ν)

def passiveDrag (H T : ℝ) := 16 * factor (2*H) T ^ 2 * T

variable {I A : Finset ι} {β b H T r ε τ u κ ν t s k R : ℝ}
  {W ρ d η : ι → ℝ} {x v y w : ι → ℝ → ℝ} {l : ι}


theorem externalLip_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hν : 0 < ν) :
    0 ≤ externalLip H T ν := by
  have := activeCoeff_nonneg hH hT
  have := activePair_nonneg hH hT
  have := factor_nonneg hH T
  unfold externalLip
  positivity

theorem passiveShift_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hν : 0 < ν) :
    0 ≤ passiveShift H T ν := by
  have := activeCoeff_nonneg hH hT
  have := activePair_nonneg hH hT
  have := factor_nonneg (show 0 ≤ 2*H by positivity) T
  unfold passiveShift
  positivity

theorem stoppedError_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hν : 0 < ν) :
    0 ≤ stoppedError H T ν := by
  have := activePair_nonneg hH hT
  have := activeSpeed_nonneg hH T
  unfold stoppedError
  positivity

namespace Meeting

variable (h : Meeting I A β b H T r W ρ d η x v y w l τ u κ ν t s ε)

include h

theorem left : Active A (ceiling H) T ρ d (stiffness I β x) x v :=
  h.actual.active h.subset h.card h.freq

theorem right : Active A (ceiling H) T η 0 (stiffness A b y) y w :=
  h.ideal.ideal_active h.card

theorem coeff (z : ℝ) (hz : z ∈ Icc 0 T) :
    |curve I β T x z - curve A b T y z| ≤ activeCoeff (ceiling H) T * ε := by
  rw [curve,curve,extend_eq _ hz,extend_eq _ hz]
  exact h.align.coeff h.left h.right hz


theorem duration : |t-s| ≤ activePair (ceiling H) T / ν * ε :=
  (h.align.stop h.left h.right h.member h.hit h.refHit).1

theorem output :
    ‖sample A x v t - sample A y w s‖ ≤ stoppedError (ceiling H) T ν * ε := by
  apply state_le (mul_nonneg
    (stoppedError_nonneg h.actual.control.pos.le h.actual.time h.hit.margin) h.align.nonneg)
  intro j
  have hz := (h.align.stop h.left h.right h.member h.hit h.refHit).2 j.val j.property
  exact ⟨(le_amp_fst _ _).trans hz, (le_amp_snd _ _).trans hz⟩

theorem external {j : ι} (hj : j ∈ A) (hk : d j = ρ j * k) :
    ‖Oop k (curve I β T x) (ρ j) t - Oop 0 (curve A b T y) (η j) s‖ ≤
      externalLip (ceiling H) T ν * ε := by
  have hH := h.actual.control.pos.le
  have hT := h.actual.time
  have hF := factor_nonneg hH T
  have hε := h.align.nonneg
  have hA := activeCoeff_nonneg hH hT
  have hρ := h.left.freq _ hj
  have hη := h.right.freq _ hj
  have hd : |d j - 0| ≤ ε := h.align.drag j hj
  have hh := h.actual.curve_control.original_compare h.ideal.curve_control h.actual.continuous
    h.ideal.continuous hk (show 0 = η j * 0 by ring) (h.actual.damp _ (h.subset hj)) le_rfl
    (mul_nonneg hA hε) h.coeff h.hit.mem h.refHit.mem

  have hi := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hρ (mul_nonneg hA hε))
    (mul_le_mul_of_nonneg_right (h.align.freq _ hj) hH))
    (mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 2 by norm_num))
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hη (add_nonneg zero_le_one hH)) hF
  unfold origDiff at hh
  rw [abs_zero,mul_zero,add_zero] at hh
  exact hh.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hi
      (mul_nonneg (sq_nonneg (factor (ceiling H) T)) hT))
    (mul_le_mul he h.duration (abs_nonneg _) (by positivity))).trans_eq
      (by unfold externalLip; ring))

theorem passive (hk : |k| ≤ 1) (hk₂ : 2 * k^2 ≤ β) (R : ℝ) :
    ‖Rop k (curve I β T x) R t - Rop 0 (curve A b T y) R s‖ ≤
      passiveShift (ceiling H) T ν * |R| * ε + passiveDrag (ceiling H) T * |R*k| := by
  have hH := h.actual.control.pos
  have hF := factor_nonneg (by positivity : 0 ≤ 2 * ceiling H) T
  have hz := h.ideal.tilt (k := 0) (by simp) (by simpa using h.ideal.beta.le)
  have he := (abs_nonneg _).trans (h.coeff _ h.hit.mem)
  have hh := (h.actual.tilt hk hk₂).transfer_compare hz h.actual.continuous h.ideal.continuous
    (rfl : R*k = R*k) (show 0 = R * 0 by ring) he h.coeff h.hit.mem h.refHit.mem

  simp only [scaleDiff, discrepancy, sub_self, abs_zero, zero_mul, add_zero, sub_zero] at hh
  have hδ := mul_le_mul_of_nonneg_left h.duration (by positivity :
    0 ≤ 4 * (1 + 2 * ceiling H) * factor (2 * ceiling H) T * |R|)
  exact hh.trans ((add_le_add le_rfl hδ).trans_eq (by unfold passiveShift passiveDrag; ring))

theorem passive_ideal (R : ℝ) :
    ‖Rop 0 (curve I β T x) R t - Rop 0 (curve A b T y) R s‖ ≤
      passiveShift (ceiling H) T ν * |R| * ε := by
  simpa using h.passive (k := 0) (by simp) (by simpa using h.actual.beta.le) R

end Meeting

theorem meet_ideal {b' : ℝ} (h : Bounded A β H T 0 0 η 0 x v)
    (h' : Bounded A b' H T 0 0 η 0 y w) (hc : A.card ≤ 3) (hl : l ∈ A)
    (ht : Hit T τ u κ ν (η l) (x l) (v l) t) (hs : Hit T τ u κ ν (η l) (y l) (w l) s)
    (hb : |β-b'| ≤ ε) (hi : ‖sample A x v 0 - sample A y w 0‖ ≤ ε) :
    Meeting A A β b' H T 0 0 η 0 η x v y w l τ u κ ν t s ε :=
  ⟨h,h', Finset.Subset.refl A,hc,by simpa only [Pi.zero_apply,add_zero] using h.freq,
    hl,ht,hs,ideal_aligned hb ((norm_nonneg _).trans hi) (sample_deviation hi) η T⟩

end Damping.Arcs
