module

public import Damping.ArcsReturn
public import Damping.ArcsEntry

@[expose] public section

/-!
# Uniform mixed return estimates in active chart coordinates

All factors apart from the input perturbations depend only on the
fixed bounds, the margin for the initial root and the lower bound on
the terminal crossing speed. None depends on the finite support.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff

def sweepBound (H T : ℝ) := traceBound (ceiling H) T
def cmpTol (H T ν : ℝ) :=
  relax (sweepBound H T) T + traceLip (sweepBound H T) T / ν + passiveLip H T

variable {H T ν ε P E D r : ℝ}

theorem sweepBound_ge (hH : 0 ≤ H) (T : ℝ) : H ≤ sweepBound H T :=
  (ceiling_ge hH).trans (traceBound_ge (hH.trans (ceiling_ge hH)) T)

theorem cmpTol_bounds (hH : 0 ≤ H) (hT : 0 ≤ T) (hν : 0 < ν) :
    relax (sweepBound H T) T ≤ cmpTol H T ν ∧
    traceLip (sweepBound H T) T ≤ cmpTol H T ν * ν ∧
    passiveLip H T ≤ cmpTol H T ν := by
  have hz := hH.trans (sweepBound_ge hH T)
  have h₁ := zero_le_one.trans (relax_ge hz hT)
  have h₂ := div_nonneg (traceLip_nonneg hz hT) hν.le
  have h₃ := passiveLip_nonneg hH hT
  refine ⟨?_, (div_le_iff₀ hν).mp ?_, ?_⟩ <;> unfold cmpTol <;> linarith

theorem cmpTol_ge (hH : 0 ≤ H) (hT : 0 ≤ T) (hν : 0 < ν) : 1 ≤ cmpTol H T ν :=
  (relax_ge (hH.trans (sweepBound_ge hH T)) hT).trans (cmpTol_bounds hH hT hν).1

variable {ι : Type*} [DecidableEq ι] {B A : Finset ι} {β E' σ m : ℝ}
  {W L ρ d η : ι → ℝ} {x v X V y w Y U : ι → ℝ → ℝ}


theorem Frame.fit (p : Frame B A β H T r W L ρ d η x v X V y w Y U)
    (hr : r ≤ ε) (h : ‖sample A x v 0 - sample A X V 0‖ ≤ D) (hν : 0 < ν)
    (hsmall : stopTol (sweepBound H T) T *
      (feedbackMix (sweepBound H T) T * (cmpTol H T ν * (frameSize H T * ε))) ≤ ν/2) :
    Fit (sweepBound H T) T (frameSize H T * ε) (frameSize H T * D)
      (cmpTol H T ν * (frameSize H T * ε)) (relax (sweepBound H T) T * (frameSize H T * D)) ν
      (curve (B ∪ A) β T x) (curve (B ∪ A) β T X) (curve A β T y) (curve A β T Y)
      (sample A x v) (sample A X V) (sample A y w) (sample A Y U) := by
  have hH := p.first.toWindow.pos.le
  have hT := p.first.time
  have hF := (frameSize_bounds hH hT).1
  have hz := hH.trans (sweepBound_ge hH T)
  have hε := hr.trans (le_mul_of_one_le_left (p.first.scale.trans hr) hF)
  have he := p.first.scale.trans hε
  have hD := mul_nonneg (zero_le_one.trans hF) ((norm_nonneg _).trans h)
  obtain ⟨h₁,h₂,h₃⟩ := cmpTol_bounds hH hT hν
  refine ⟨mul_le_mul_of_nonneg_right h₁ he, le_rfl, ?_, by simpa using p.card, ?_, hsmall⟩
  · rw [mul_right_comm _ _ ν]
    exact mul_le_mul_of_nonneg_right h₂ he
  · intro u hu
    have ha := zero_le_one.trans (cmpTol_ge hH hT hν)
    exact (p.offset h hu).trans (mul_le_mul (mul_le_mul h₃ hε p.first.scale ha)
      (le_mul_of_one_le_left hD (relax_ge hz hT)) hD (mul_nonneg ha he))


def sweepError (H T ν β E m : ℝ) :=
  feedbackMix (sweepBound H T) T * (cmpTol H T ν * (frameSize H T * entrySize β E m))

def sweepCost (H T ν β E m : ℝ) :=
  stopCost (sweepBound H T) T ν * sweepError H T ν β E m *
  (relax (sweepBound H T) T * (frameSize H T * entrySize β E m))

def sweepRadius (H T ν β E m : ℝ) :=
  stopTol (sweepBound H T) T * sweepError H T ν β E m

theorem sweepCost_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hν : 0 < ν)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m) :
    0 ≤ sweepCost H T ν β E m := by
  have hz := hH.trans (sweepBound_ge hH T)
  have h₁ := zero_le_one.trans (cmpTol_ge hH hT hν)
  have h₂ := zero_le_one.trans (relax_ge hz hT)
  have h₃ := zero_le_one.trans (frameSize_bounds hH hT).1
  have h₄ := zero_le_one.trans (entrySize_bounds hβ hE hm).1
  have h₅ := zero_le_one.trans (feedbackMix_ge hz T)
  have h₆ := stopCost_nonneg hz hν T
  unfold sweepCost sweepError
  positivity

theorem sweepCost_eq (H T ν β E m ε D : ℝ) :
    stopCost (sweepBound H T) T ν *
      (feedbackMix (sweepBound H T) T *
        (cmpTol H T ν * (frameSize H T * (entrySize β E m * ε)))) *
      (relax (sweepBound H T) T * (frameSize H T * (entrySize β E m * D))) =
      sweepCost H T ν β E m * ε * D := by
  unfold sweepCost sweepError
  ac_rfl

variable {i l : A} {a b : Modal.Mark.Chart ↥A} {τ u κ s t S Q : ℝ}

theorem SignedEntry.fit (h : SignedEntry B A W β E E' r σ m ε D x v X V y w Y U i a b)
    (p : Frame B A β H T r W L ρ d η x v X V y w Y U)
    (hν : 0 < ν) (hsmall : sweepRadius H T ν β E m * ε ≤ ν/2) :
    Fit (sweepBound H T) T
      (frameSize H T * (entrySize β E m * ε)) (frameSize H T * (entrySize β E m * D))
      (cmpTol H T ν * (frameSize H T * (entrySize β E m * ε)))
      (relax (sweepBound H T) T * (frameSize H T * (entrySize β E m * D))) ν
      (curve (B ∪ A) β T x) (curve (B ∪ A) β T X) (curve A β T y) (curve A β T Y)
      (sample A x v) (sample A X V) (sample A y w) (sample A Y U) := by
  obtain ⟨hr,_,hh⟩ := h.entry p
  exact p.fit hr hh.gap hν (by simpa only [sweepRadius, sweepError, mul_assoc] using hsmall)


theorem SignedEntry.stopped (h : SignedEntry B A W β E E' r σ m ε D x v X V y w Y U i a b)
    (p : Frame B A β H T r W L ρ d η x v X V y w Y U)
    (z : Arrivals T τ u κ ν l (onSet A ρ) (onSet A η)
      (sample A x v) (sample A X V) (sample A y w) (sample A Y U) s t S Q)
    (hsmall : sweepRadius H T ν β E m * ε ≤ ν/2) :
    ‖sample A x v s - sample A X V t - (sample A y w S - sample A Y U Q)‖ ≤
      sweepCost H T ν β E m * ε * D := by
  obtain ⟨hr,hx,hh⟩ := h.entry p
  have hb := p.box hr hx hh
  exact (hb.stopped z (h.fit p z.first.margin hsmall)).2.trans_eq
    (sweepCost_eq H T ν β E m ε D)

/-- On a return the observer is the same physical label at both ends.
No condition is placed on the value of its initial pair. -/
theorem SignedEntry.external (h : SignedEntry B A W β E E' r σ m ε D x v X V y w Y U i a b)
    (p : Frame B A β H T r W L ρ d η x v X V y w Y U)
    (z : Arrivals T τ u κ ν l (onSet A ρ) (onSet A η)
      (sample A x v) (sample A X V) (sample A y w) (sample A Y U) s t S Q)
    (hsmall : sweepRadius H T ν β E m * ε ≤ ν/2)
    {j : ι} (hj : j ∈ A) {k : ℝ} (hk : d j = ρ j * k) :
    ‖Oop k (curve (B ∪ A) β T x) (ρ j) s - Oop k (curve (B ∪ A) β T X) (ρ j) t -
      (Oop 0 (curve A β T y) (η j) S - Oop 0 (curve A β T Y) (η j) Q)‖ ≤
      sweepCost H T ν β E m * ε * D := by
  obtain ⟨hr,hx,hh⟩ := h.entry p
  have hb := p.box hr hx hh
  have hH := p.first.toWindow.pos.le
  have hρ := (p.freq _ hj).trans (ceiling_ge hH)
  have hη := (p.ideal.ideal_active p.card).freq _ hj
  have hd := p.first.damp _ (Finset.subset_union_right hj)
  have hd' := (p.first.shear _ (Finset.subset_union_right hj)).trans hρ
  have he := hr.trans (le_mul_of_one_le_left (p.first.scale.trans hr)
    (frameSize_bounds hH p.first.time).1)
  have hp := hb.external z (h.fit p z.first.margin hsmall) p.first.curve_control
    p.second.curve_control p.ideal.curve_control p.ideal'.curve_control p.first.continuous
    p.second.continuous p.ideal.continuous p.ideal'.continuous hρ hη hk hd hd'
    ((p.approx _ hj).trans he) ((abs_of_nonneg hd).trans_le ((p.damp _ hj).trans he))
  exact hp.trans_eq (sweepCost_eq H T ν β E m ε D)

end Damping.Arcs
