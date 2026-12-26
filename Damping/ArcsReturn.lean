module

public import Damping.ArcsColumn

@[expose] public section

/-!
# Comparing two stopped return maps by finite differences

All four moving endpoints belong to one prescribed crossing window.
The orientation may be negative. The estimates concern the full active
endpoint, the duration and the undivided external fundamental matrix.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Gevrey.EventDiff (coordinate coordinate_le timeError)

variable {ι : Type*} [Fintype ι] {H T ε P E D τ r σ m s t S U : ℝ}
  {ρ d η : ι → ℝ} {a b c q : ℝ → ℝ}
  {f g y j : ℝ → Modal.State ι} {i : ι}

abbrev AtMark (T τ r σ m : ℝ) (i : ι) (ρ : ι → ℝ) (f : ℝ → Modal.State ι) (s : ℝ) :=
  Hit T τ r σ m (ρ i) (fun u => (f u).1 i) (fun u => (f u).2 i) s

def normal (i : ι) (σ : ℝ) : Modal.State ι →L[ℝ] ℝ := σ • coordinate i

theorem Gate.normal_le (h : Gate T τ r σ m) (i : ι) (z : Modal.State ι) :
    |normal i σ z| ≤ ‖z‖ := (h.abs_mul _).trans_le (coordinate_le i _)

omit [Fintype ι] in
theorem atMark_zero (h : AtMark T τ r σ m i ρ f s) : normal i σ (f s) = 0 :=
  (congrArg (σ * ·) h.zero).trans (mul_zero _)

omit [Fintype ι] in
theorem atMark_speed (h : AtMark T τ r σ m i η y S) (c : ℝ → ℝ)
    (u : ℝ) (hu : u ∈ Icc (τ-r) (τ+r)) : m ≤ normal i σ (velocity η 0 c y u) := by
  simpa [normal, velocity, Cascade.ShortArcs.drift] using h.sign_speed u hu

structure Arrivals (T τ r σ m : ℝ) (i : ι) (ρ η : ι → ℝ)
    (f g y j : ℝ → Modal.State ι) (s t S U : ℝ) : Prop where
  first : AtMark T τ r σ m i ρ f s
  second : AtMark T τ r σ m i ρ g t
  ideal : AtMark T τ r σ m i η y S
  ideal' : AtMark T τ r σ m i η j U

theorem Box.times (h : Box H T ε P ρ d η a b c q f g y j)
    (z : Arrivals T τ r σ m i ρ η f g y j s t S U)
    (ht : traceLip H T * ε ≤ E*m) :
    |s-S| ≤ E ∧ |t-U| ≤ E := by
  have he : ∀ i, |d i - (0 : ι → ℝ) i| ≤ ε := by simpa using h.damp
  have hx := h.first.diff h.ideal h.freq he h.fit h.scalar.first z.ideal.mem
  have hv := h.second.diff h.ideal' h.freq he h.fit' h.scalar.second z.ideal'.mem
  have hs := (div_le_iff₀ z.first.margin).mpr ht
  exact ⟨(z.first.difference z.ideal (h.first.pair i)
    ((coordinate_le i _).trans hx)).trans hs,
    (z.second.difference z.ideal' (h.second.pair i)
    ((coordinate_le i _).trans hv)).trans hs⟩


/-- The mixed passive offset and the active-cardinality bound close
the feedback. A single additional hypothesis makes the time error
small enough for the signed transversality estimate. -/
structure Fit (H T ε P E D m : ℝ) (a b c q : ℝ → ℝ)
    (f g y j : ℝ → Modal.State ι) : Prop where
  tol : relax H T * ε ≤ E
  gap : relax H T * P ≤ D
  time : traceLip H T * ε ≤ E * m
  card : Fintype.card ι ≤ 3
  offset : ∀ u ∈ Icc 0 T, |(a u - Modal.coeff 0 (f u)) - (b u - Modal.coeff 0 (g u)) -
    ((c u - Modal.coeff 0 (y u)) - (q u - Modal.coeff 0 (j u)))| ≤ E*D
  small : stopTol H T * (feedbackMix H T * E) ≤ m/2

theorem Box.stopped (h : Box H T ε P ρ d η a b c q f g y j)
    (z : Arrivals T τ r σ m i ρ η f g y j s t S U)
    (w : Fit H T ε P E D m a b c q f g y j) :
    |s - t - (S - U)| ≤ timeError (stopSize H) m *
      (stopTol H T * (feedbackMix H T * E)) * D ∧
    ‖f s - g t - (y S - j U)‖ ≤ stopCost H T m * (feedbackMix H T * E) * D := by
  have hH := h.first.control.pos.le
  have hD := h.scalar.change.trans (h.gap w.gap)
  have hE := h.scalar.small.trans (h.tol w.tol)
  have hE' := le_mul_of_one_le_left hE (feedbackMix_ge hH T)
  have hz := h.times z w.time
  have hs := (h.active w.tol w.gap w.card w.offset).2
  have he := z.ideal.toGate
  exact (hs.stop (he.normal_le i) hH he.margin hD z.first.mem z.second.mem z.ideal.mem
    z.ideal'.mem (he.inside.trans Ioo_subset_Icc_self) (Ioo_subset_Icc_self z.ideal.arrival)
    (Ioo_subset_Icc_self z.ideal'.arrival) (atMark_zero z.first) (atMark_zero z.second)
    (atMark_zero z.ideal) (atMark_zero z.ideal') (atMark_speed z.ideal c) w.small
    (hz.1.trans hE') (hz.2.trans hE')).2


theorem Box.external (h : Box (traceBound H T) T ε P ρ d η a b c q f g y j)
    (z : Arrivals T τ r σ m i ρ η f g y j s t S U)
    (w : Fit (traceBound H T) T ε P E D m a b c q f g y j)
    (ha : Control H T a) (hb : Control H T b) (hc : Control H T c) (hq : Control H T q)
    (ha' : Continuous a) (hb' : Continuous b) (hc' : Continuous c) (hq' : Continuous q)
    {R L k e : ℝ} (hR : |R| ≤ H) (hL : |L| ≤ H)
    (he : e = R*k) (he₀ : 0 ≤ e) (he₁ : e ≤ H) (hRL : |R-L| ≤ ε) (heε : |e| ≤ ε) :
    ‖Oop k a R s - Oop k b R t - (Oop 0 c L S - Oop 0 q L U)‖ ≤
      stopCost (traceBound H T) T m * (feedbackMix (traceBound H T) T * E) * D := by
  have hE := h.scalar.small.trans (h.tol w.tol)
  have hE' := le_mul_of_one_le_left hE (feedbackMix_ge h.first.control.pos.le T)
  have hz := h.times z w.time
  have hs := h.active w.tol w.gap w.card w.offset
  have hg := z.ideal.toGate
  exact hs.2.original h.scalar ha hb hc hq ha' hb' hc' hq' hR hL he he₀ he₁ hRL heε
    (w.tol.trans hE') w.gap hs.1 (hg.normal_le i) hg.margin z.first.mem z.second.mem
    z.ideal.mem z.ideal'.mem (hg.inside.trans Ioo_subset_Icc_self)
    (Ioo_subset_Icc_self z.ideal.arrival) (Ioo_subset_Icc_self z.ideal'.arrival)
    (atMark_zero z.first) (atMark_zero z.second) (atMark_zero z.ideal) (atMark_zero z.ideal')
    (atMark_speed z.ideal c) w.small (hz.1.trans hE') (hz.2.trans hE')

end Damping.Arcs
