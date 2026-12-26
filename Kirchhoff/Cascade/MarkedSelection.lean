module

public import Kirchhoff.Cascade.MarkTemplates
public import Kirchhoff.Cascade.BandSchedule
public import Kirchhoff.Cascade.PassiveRoute

@[expose] public section

set_option linter.concreteInstances false

/-!
# Choosing the factors and waiting rule for a modal itinerary

The marked coefficients and the whole connecting coefficient are computed
from the finite-dimensional modal flow. All signed types are tested. The
initial and final marked intervals use compatible time units, so the
resulting infinite physical route has the marked periods used for the
angle tests.
-/

noncomputable section

namespace Kirchhoff.Cascade.MarkTemplates

open Factors Modal Set Function Filter PassiveRoute Parameters
open scoped Topology

variable {a f g β E α κ lo hi : ℝ} {S : Set EdgeData} {V : Set Key}
  {T : Key → ℝ} {y : Key → Pair} {p K : ℕ} [NeZero p] {b : Values p}
  {σ : Type*} {v : σ → Bool → Fin 2 → ℝ}
  {w : σ → EdgeData → State (Fin 3)} {L R : σ → EdgeData → ℕ → ℝ}

def family (a β : ℝ) (y : Key → Pair) (T : Key → ℝ)
    (v : σ → Bool → Fin 2 → ℝ) (w : σ → EdgeData → State (Fin 3))
    (L R : σ → EdgeData → ℕ → ℝ) (s : σ) (e : EdgeData) : Piece where
  P := markedCoeffs β a y v (s, false) e
  S := branchDurations a T (s, false) e
  Q := markedCoeffs β a y v (s, true) e
  T := branchDurations a T (s, true) e
  c := profile β (triple e) (w s e)
  L := L s e
  R := R s e

/-- Physical data of a mark in original time units. -/
def coeffAt (β a f g : ℝ) (b : Values p) (y : Key → Pair) : ℕ → ℝ → ℝ :=
  markProfiles β a f g b (y ∘ atMark a f g b)

theorem coeff_half (hv : ∀ s d j, v s d j ^ 2 = 1) (s : σ) (r : ℕ) :
    markedCoeffs β a y v (s, side r) (edgeData a f g b (r / 2)) =
      fun t => coeffAt β a f g b y (halfMark r) (t / a ^ (r / 2 / 4)) := by
  simp only [markedCoeffs, profiles, branchStates, signedState, key_half]
  rw [show endpoint (side r) (edgeData a f g b (r / 2)) =
      (a ^ (r / 2 / 4))⁻¹ • markFreq a f g b (halfMark r) from endpoint_half a f g b r]
  exact profile_of_sign_dilate β _ _ _ (hv s (side r))

variable (w L R) (tag : ℕ → σ)

theorem source (ha : 0 < a) (hv : ∀ s d j, v s d j ^ 2 = 1) (m : ℕ) :
    let X := sequence (family a β y T v w L R) a f g b tag m
    X.P = (fun t => coeffAt β a f g b y m (t / a ^ (m / 4))) ∧
      X.S = a ^ (m / 4) * physicalDuration a f g b T m := by
  have hp := coeff_half (a := a) (b := b) (f := f) (g := g) (y := y) (β := β)
    hv (tag m) (2*m)
  have ht := duration_half ha f g b T (2*m)
  rw [show side (2*m) = false by simp [side], show (2*m)/2 = m by omega,
    show halfMark (2*m) = m by unfold halfMark; omega] at hp ht
  exact ⟨hp, ht⟩

theorem target (ha : 0 < a) (hv : ∀ s d j, v s d j ^ 2 = 1) (m : ℕ) :
    let X := sequence (family a β y T v w L R) a f g b tag m
    X.Q = (fun t => coeffAt β a f g b y (m+1) (t / a ^ (m / 4))) ∧
      X.T = a ^ (m / 4) * physicalDuration a f g b T (m+1) := by
  have hp := coeff_half (a := a) (b := b) (f := f) (g := g) (y := y) (β := β)
    hv (tag m) (2*m+1)
  have ht := duration_half ha f g b T (2*m+1)
  rw [show side (2*m+1) = true by unfold side; exact decide_eq_true (by omega),
    show (2*m+1)/2 = m by omega,
    show halfMark (2*m+1) = m+1 by unfold halfMark; omega] at hp ht
  exact ⟨hp, ht⟩

/-- The common time and coefficient equations hold for the actual
infinite itinerary, regardless of the chosen sign lifts. -/
theorem joined (ha : 0 < a) (hv : ∀ s d j, v s d j ^ 2 = 1) :
    Joined a (sequence (family a β y T v w L R) a f g b tag) := by
  have hs := source (β := β) (b := b) (f := f) (g := g) (y := y) (T := T)
    w L R tag ha hv
  have ht := target (β := β) (b := b) (f := f) (g := g) (y := y) (T := T)
    w L R tag ha hv
  constructor
  · intro m
    rw [(ht m).2, (hs (m+1)).2]
    field_simp
  · intro m u _
    rw [(ht m).1, (hs (m+1)).1, (ht m).2, (hs (m+1)).2]
    have hh (q : ℕ) (z : ℝ) : a ^ q * z * u / a ^ q = z * u := by field_simp
    simp only [hh]

private theorem euclidean_scaled {c : ℝ → ℝ} {t d : ℝ} (hc : Continuous c)
    (ht : 0 < t) (hd : 0 < d) (ρ : ℝ) :
    PassiveTransfer.euclidean (fun u => c (u / d)) (d⁻¹ * ρ) 0 (d * t) =
      periodOp c t ρ := by
  have hc' : Continuous (fun u => c (u / d)) := hc.comp (continuous_id.div_const d)
  rw [euclidean_eq_periodOp hc' (mul_pos hd ht).le, inv_mul_eq_div]
  exact congrArg asOp (Hill.transfer_rescale hc.continuousOn ht.le hd ρ)

/-- The period matrices used by the waiting model are exactly those
tested on the physical profiles. -/
theorem route_periods (ha : 0 < a) (hv : ∀ s d j, v s d j ^ 2 = 1)
    (ht : ∀ m, 0 < physicalDuration a f g b T m) :
    (route a f g b (sequence (family a β y T v w L R) a f g b tag)).U =
      physicalPeriods a f g b (coeffAt β a f g b y) (physicalDuration a f g b T) := by
  funext i m
  obtain ⟨hp, hs⟩ := source (β := β) (b := b) (f := f) (g := g) (y := y) (T := T)
    w L R tag ha hv m
  have hc : Continuous (coeffAt β a f g b y m) := profile_continuous β _ _
  have h := pow_pos ha (m / 4)
  simp only [route, hp, hs]
  exact euclidean_scaled hc (ht m) h (Ω a f g b i)


/-- Joint continuity on a prescribed active box follows from continuity
of the finite-dimensional initial states and durations. Return cuts need no
continuity in this step. -/
theorem continuation
    (hbox : ∀ b : Values p, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S)
    (hV : ∀ d, MapsTo (key a d) S V)
    (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hw : ∀ s, ContinuousOn (w s) S)
    (hr : ∀ s m, ∀ b : Values p, b ∈ box lo hi →
      (family a β y T v w L R s (edgeData a f g b m)).Regular) :
    Continuation (family a β y T v w L R) p a f g lo hi where
  regular := hr
  mark s m out := by
    have h (d : Bool) := continuous_profile β
      (continuous_on_box hbox (continuous_endpoint d).continuousOn m)
      (continuous_on_box hbox (continuousOn_signedState (v s d) hy (hV d)) m)
    cases out
    · exact h true
    · exact h false
  period s m out := by
    have h (d : Bool) := continuous_on_box hbox (continuousOn_duration a hT (hV d)) m
    cases out
    · exact h true
    · exact h false
  connection s m := continuous_profile β
    (continuous_on_box hbox continuous_triple.continuousOn m)
    (continuous_on_box hbox (hw s) m)


open Frequencies

/-- Apply the exclusions simultaneously to every signed template. Every
sequence of signs then admits the chronological rule evaluated on the
actual model, with no dependence on the later cutoff. -/
theorem select [Kirchhoff.Cascade.Growth] [Speed a] [Finite σ]
    (hp : 2 * K + 6 < p) (ha : 1 < a) (hα : 0 < α) (hκ : 0 < κ)
    (hk : κ = Real.log a / 3) (hβ : 0 < β) (hE : 0 < E)
    (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) (hhi : lo < hi)
    (hv : ∀ s d j, v s d j ^ 2 = 1)
    (hc : Continuation (family a β y T v w L R) p a f g lo hi) :
    ∃ b : Values p, b ∈ box lo hi ∧ Avoids (family a β y T v w L R) a f g b K ∧
      Injective (Factors.Ω a f g b) ∧
      (∀ i : Label, f * lo * a ^ i.1 ≤ Factors.Ω a f g b i ∧
        Factors.Ω a f g b i ≤ g * hi * a ^ i.1) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
        η * max (Factors.Ω a f g b i) (Factors.Ω a f g b j) ≤
          |Factors.Ω a f g b i - Factors.Ω a f g b j|) ∧
      ∀ tag : ℕ → σ,
        let X := sequence (family a β y T v w L R) a f g b tag
        let r := route a f g b X
        Joined a X ∧ Prepared r K ∧ WithWaits a α κ β E (Factors.Ω a f g b) K r.model.U := by
  obtain ⟨b, hb, havoid, hij, hbd, ⟨η, hη, hsep⟩, hprep⟩ :=
    hc.choose hp ha hf hfg hlo hhi
  refine ⟨b, hb, havoid, hij, hbd, ⟨η, hη, hsep⟩, ?_⟩
  intro signs
  have hj := joined (β := β) (y := y) (T := T) (b := b) (f := f) (g := g)
    w L R signs (zero_lt_one.trans ha) hv
  have hregular := fun m => hc.regular (signs m) m b hb
  have hmarks := markedPeriods (K := K) (f := f) (g := g) (b := b)
    (F := family a β y T v w L R) signs hregular hj
  unfold Avoids at havoid
  exact ⟨hj, hprep signs hj, withWaits ha hα hκ hk hβ hE (mul_pos hf hlo)
    (fun i => (hbd i).1) hη hsep havoid hmarks⟩

end Kirchhoff.Cascade.MarkTemplates
