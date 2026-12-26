module

public import Damping.ArcsTrace
public import Damping.ArcsMotion

@[expose] public section

/-!
# Active coordinates in a fixed normed space

The sample is the restriction to the active labels, with no variable
outside the window of the arc. The extension used to form transfer
operators does not change the sampled differential equation.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Cascade.ShortArcs (state_le coords_le drift)

variable {ι : Type*}

def sample (A : Finset ι) (x v : ι → ℝ → ℝ) (u : ℝ) : Modal.State ↥A :=
  (fun i => x i.val u, fun i => v i.val u)

def onSet (A : Finset ι) (ρ : ι → ℝ) (i : A) := ρ i.val

variable {A : Finset ι} {β H T r ε t : ℝ} {W ρ d : ι → ℝ}
  {c : ℝ → ℝ} {x v y w : ι → ℝ → ℝ}

theorem sample_coeff (A : Finset ι) (x v : ι → ℝ → ℝ) (u : ℝ) :
    Modal.coeff 0 (sample A x v u) = mass A x u := by
  rw [Modal.coeff,zero_add]
  exact Finset.sum_coe_sort A (fun i => x i u ^ 2)

theorem sample_diff (hε : 0 ≤ ε)
    (hs : ∀ i ∈ A, amp (x i t - y i t) (v i t - w i t) ≤ ε) :
    ‖sample A x v t - sample A y w t‖ ≤ ε := by
  apply state_le hε
  intro i
  exact ⟨(le_amp_fst _ _).trans (hs i.val i.property),
    (le_amp_snd _ _).trans (hs i.val i.property)⟩

theorem Signals.track (h : Signals A H T ρ d c x v) :
    Track T (onSet A ρ) (onSet A d) c (sample A x v) := by
  intro u hu
  have hx : HasDerivWithinAt (fun t (i : A) => x i.val t)
      (fun i : A => ρ i.val * v i.val u) (Icc 0 T) u :=
    hasDerivWithinAt_pi.mpr (fun i : A => (h.solves i.val i.property u hu).1)
  have hv : HasDerivWithinAt (fun t (i : A) => v i.val t)
      (fun i : A => -ρ i.val * c u * x i.val u - 2 * d i.val * v i.val u) (Icc 0 T) u :=
    hasDerivWithinAt_pi.mpr (fun i : A => (h.solves i.val i.property u hu).2)
  refine (hx.prodMk hv).congr_deriv ?_
  apply Prod.ext <;> funext i
  · simp [motion, drift, friction, sample, onSet]
  · simp [motion, drift, friction, sample, onSet]
    ring

theorem Active.trace (h : Active A H T ρ d c x v) :
    Trace (traceBound H T) T (onSet A ρ) (onSet A d) c (sample A x v) := by
  have hH := h.control.pos.le
  have hh := traceBound_ge hH T
  refine ⟨h.control.enlarge hh, fun i => (h.freq i.val i.property).trans hh,
    fun i => h.damp i.val i.property, fun i => (h.drag i.val i.property).trans hh,
    ?_, h.toSignals.track⟩
  intro u hu
  apply state_le (hH.trans hh)
  intro i
  have hp := (h.amp_le i.property hu).trans (le_add_of_nonneg_left hH)
  exact ⟨(le_amp_fst _ _).trans hp,(le_amp_snd _ _).trans hp⟩

theorem Trace.extend [Fintype ι] {f : ℝ → Modal.State ι}
    (h : Trace H T ρ d c f) :
    Trace H T ρ d (Arcs.extend T c) f := by
  refine ⟨h.control.congr (fun _ hu => extend_eq _ hu), h.freq, h.damp, h.drag, h.state, ?_⟩
  intro u hu
  rw [extend_eq _ hu]
  exact h.track u hu


theorem Bounded.trace {I : Finset ι} (h : Bounded I β H T r W ρ d x v)
    (hA : A ⊆ I) (hc : A.card ≤ 3) (hρ : ∀ i ∈ A, |ρ i| ≤ H) :
    Trace (traceBound (ceiling H) T) T (onSet A ρ) (onSet A d)
      (curve I β T x) (sample A x v) :=
  (h.active hA hc hρ).trace.extend

theorem Bounded.trace_ideal (h : Bounded A β H T 0 0 ρ 0 x v) (hc : A.card ≤ 3) :
    Trace (traceBound (ceiling H) T) T (onSet A ρ) 0 (curve A β T x) (sample A x v) :=
  (h.ideal_active hc).trace.extend

section Trace

variable [Fintype ι] {f g : ℝ → Modal.State ι} {η e : ι → ℝ} {b : ℝ → ℝ}

theorem Trace.pair (h : Trace H T ρ d c f) (i : ι) :
    Damped T (ρ i) (d i) c (fun u => (f u).1 i) (fun u => (f u).2 i) :=
  fun _ hu => track_components h.track hu i

def traceLip (H T : ℝ) :=
  factor H T * (1 + (H + H + 2) * (factor H T * H) * T)

theorem traceLip_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) : 0 ≤ traceLip H T := by
  have := factor_nonneg hH T
  unfold traceLip
  positivity

theorem Trace.diff (h : Trace H T ρ d c f) (h' : Trace H T η e b g)
    (hρ : ∀ i, |ρ i - η i| ≤ ε) (hd : ∀ i, |d i - e i| ≤ ε)
    (hf : ‖f 0 - g 0‖ ≤ ε) (hc : ∀ u ∈ Icc 0 T, |c u - b u| ≤ ε)
    (ht : t ∈ Icc 0 T) :
    ‖f t - g t‖ ≤ traceLip H T * ε := by
  have hH := h.control.pos.le
  have hε := (norm_nonneg _).trans hf
  have hT := h.control.time
  have hF := factor_nonneg hH T
  apply state_le (mul_nonneg (traceLip_nonneg hH hT) hε)
  intro i
  have hzero := coords_le (f 0 - g 0) i
  have hdev := amp_le (hzero.1.trans hf) (hzero.2.trans hf)
  have hz := h'.state 0 (left_mem_Icc.mpr hT)
  have hg := coords_le (g 0) i
  have hp := amp_le (hg.1.trans hz) (hg.2.trans hz)
  have hh := h.control.compare h'.control (h.damp i) (h'.damp i)
    (h.pair i) (h'.pair i) hε hc ht
  have he := add_le_add (add_le_add (mul_le_mul_of_nonneg_right (h.freq i) hε)
    (mul_le_mul_of_nonneg_right (hρ i) hH))
    (mul_le_mul_of_nonneg_left (hd i) (by norm_num : (0:ℝ) ≤ 2))
  have hw := mul_le_mul he (mul_le_mul_of_nonneg_left hp hF)
    (mul_nonneg hF (amp_nonneg _ _)) (by positivity)
  have hu : amp ((f t).1 i - (g t).1 i) ((f t).2 i - (g t).2 i) ≤ traceLip H T * ε :=
    hh.trans ((mul_le_mul_of_nonneg_left
      (add_le_add hdev (mul_le_mul_of_nonneg_right hw hT)) hF).trans_eq
      (by unfold traceLip; ring))
  exact ⟨(le_amp_fst _ _).trans hu, (le_amp_snd _ _).trans hu⟩

end Trace

end Damping.Arcs
