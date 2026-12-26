module

public import Damping.ArcsLink
public import Damping.ArcsDerivative
public import Weights.InverseObserved

@[expose] public section

/-!
# Physical measurements for the inverse step

The input and output slot maps may be different. They are required
to retain a label only at the coordinates that carry an exterior
weight. No quotient by an initial pair is used.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs
open Weights.Inverse (Observed ObservedPair Transfer)
open Cascade.UniformInverse (Space)

variable {ι J K : Type*}

def readSlots (γ : J → K) (v : Modal.State K) : Space J :=
  fun j => (v.1 (γ j), v.2 (γ j))

theorem readSlots_le [Fintype J] [Fintype K] (γ : J → K) (v : Modal.State K) :
    ‖readSlots γ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  intro j
  have h := Cascade.ShortArcs.coords_le v (γ j)
  exact amp_le h.1 h.2

theorem readSlots_sub (γ : J → K) (v w : Modal.State K) :
    readSlots γ v - readSlots γ w = readSlots γ (v-w) := rfl

theorem exists_ratio {ρ d : ℝ} (hd : 0 ≤ d) (hs : d ≤ |ρ|) :
    ∃ k, d = ρ*k ∧ |k| ≤ 1 ∧ 0 ≤ ρ*k := by
  by_cases h : ρ = 0
  · subst ρ
    have hz : d = 0 := le_antisymm (by simpa using hs) hd
    exact ⟨0,by simp [hz]⟩
  have he : d = ρ * (d/ρ) := by field_simp
  refine ⟨d/ρ, he, ?_, hd.trans_eq he⟩
  rw [abs_div, abs_of_nonneg hd]
  exact (div_le_one (abs_pos.mpr h)).mpr hs


variable [Fintype J]

structure Slots (i : K) (α ω : J → K) (χ : Space J → Modal.Mark.Chart K) (s : J → ℝ) : Prop where
  other : ∀ j, α j ≠ i
  same : ∀ j, s j < 1 → α j = ω j
  pad : ∀ v j, χ v (α j) = v j
  lip : ∀ v w j, j ≠ i → ‖χ v j - χ w j‖ ≤ ‖v-w‖

variable [DecidableEq ι] {A B : Finset ι} {i l : A} {α ω : J → A}
  {χ : Space J → Modal.Mark.Chart ↥A} {s : J → ℝ} {z Z : Space J}
  {β H T r E E' E'' σ τ u κ ν m ε ε' δ t S t' S' : ℝ}
  {W L ρ d η : ι → ℝ} {P Q x v y w P' Q' X V Y U : ι → ℝ → ℝ}
  {F : Space J → Space J} {M : J → Space J → Transfer}

theorem Slots.input (a : Slots i α ω χ s)
    (h : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i (χ z))
    (j : J) :
    (x (α j).val 0,v (α j).val 0) = z j ∧ (y (α j).val 0,w (α j).val 0) = z j :=
  ⟨(h.other (a.other j)).1.trans (a.pad _ _), (h.other (a.other j)).2.trans (a.pad _ _)⟩

theorem Slots.actual (a : Slots i α ω χ s)
    (h : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l (χ z) t S)
    {j : J} (hj : s j < 1) {k : ℝ} (hk : d (α j).val = ρ (α j).val * k) :
    readSlots ω (sample A x v t) j =
      Oop k (curve (B ∪ A) β T x) (ρ (α j).val) t (z j) := by
  rw [← (a.input h.toStartAt j).1]
  have hz := h.actual.original (Finset.subset_union_right (α j).property) hk h.hit.mem
  rw [readSlots,← a.same j hj]
  exact hz


/-- The fixed passive input and the common total energy can be arbitrary
within the signed slice. Both nominal identifications use the same
reference energy E. -/
theorem Slots.observed (a : Slots i α ω χ s)
    (p : Band B A β H T r W L ρ d η) (g : Slice B W β H T r E E' σ m ε P Q)
    (h : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l (χ z) t S)
    (h' : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q X V Y U i l (χ Z) t' S')
    (hz : m^2 ≤ Modal.Mark.margin β E 0 0 i (χ z))
    (hZ : m^2 ≤ Modal.Mark.margin β E 0 0 i (χ Z))
    (hf : F z = readSlots ω (sample A y w S))
    (hf' : F Z = readSlots ω (sample A Y U S'))
    (hm : ∀ j, s j < 1 → M j z = Oop 0 (curve A β T y) (η (α j).val) S)
    (hm' : ∀ j, s j < 1 → M j Z = Oop 0 (curve A β T Y) (η (α j).val) S')
    (hs : sweepRadius H T ν β E m * ε ≤ ν/2)
    (hc : sweepCost H T ν β E m * ε ≤ δ)
    (he : externalLip (ceiling H) T ν * (referenceSize β E m H T * ε) ≤ δ) :
    Observed F M s z Z (readSlots ω (sample A x v t)) (readSlots ω (sample A X V t')) δ := by
  have hp := h'.toStartAt.frame h.toStartAt p
  have hq := h'.toStartAt.signed h.toStartAt p g hZ hz (norm_nonneg _) (a.lip Z z)
  have ha := h'.arrivals h
  have hd := mul_le_mul_of_nonneg_right hc (norm_nonneg (Z-z))
  constructor
  · rw [hf,hf',readSlots_sub,readSlots_sub,readSlots_sub]
    exact (readSlots_le _ _).trans ((hq.stopped hp ha hs).trans hd)

  · intro j hj
    have hi := (α j).property
    have hI : (α j).val ∈ B ∪ A := Finset.subset_union_right hi
    obtain ⟨k,hk,_⟩ := exists_ratio (h.actual.damp _ hI) (h.actual.shear _ hI)
    rw [hm _ hj,hm' _ hj]
    exact ⟨_,_,a.actual h hj hk, a.actual h' hj hk,
      ((h'.meet p g hZ).external hi hk).trans he, (hq.external hp ha hs hi hk).trans hd⟩

/-- Two actual steps with the same stored active input. Direct control
of the external matrix avoids division by a small coordinate. -/
theorem Slots.actual_pair (a : Slots i α ω χ s)
    (p : Band B A β H T r W L ρ d η)
    (g : Slice B W β H T r E E' σ m ε P Q)
    (g' : Slice B W β H T r E E'' σ m ε' P' Q')
    (h : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l (χ z) t S)
    (h' : StoppedAt B A β H T r E E'' σ τ u κ ν W ρ d η P' Q' X V Y U i l (χ z) t' S')
    (hz : m^2 ≤ Modal.Mark.margin β E 0 0 i (χ z))
    (hc : outputLip H T m ν * (|E'-E''| + distance B L P Q P' Q') ≤ δ)
    (he : originalLip H T m ν * H * (|E'-E''| + distance B L P Q P' Q') ≤ δ) :
    ObservedPair s z (readSlots ω (sample A x v t)) (readSlots ω (sample A X V t')) δ := by
  have h₀ := h.toStartAt.section h'.toStartAt p g g' hz hz le_rfl (fun _ _ => by simp)
  have heq := h.toStartAt.delta h'.toStartAt p g g' hz hz 0
  rw [zero_add] at heq

  constructor
  · intro j
    have hb := h₀.output h.actual h'.actual p.weight l.property h.hit h'.hit _ (ω j).property
    rw [heq] at hb
    exact hb.trans hc
  · intro j hj
    have hi := (α j).property
    have hI : (α j).val ∈ B ∪ A := Finset.subset_union_right hi
    obtain ⟨k,hk,hk',hk₀⟩ := exists_ratio (h.actual.damp _ hI) (h.actual.shear _ hI)
    refine ⟨_,_,a.actual h hj hk, a.actual h' hj hk, ?_⟩
    have hD := (h₀.parts (fun _ hi => p.weight.nonneg _ (Finset.subset_union_left hi)) β).1
    have ht := h₀.original h.actual h'.actual p.weight l.property h.hit h'.hit hk' hk₀
    rw [heq] at hD ht
    have hH := p.window.pos.le
    have hT := p.window.time
    have hν := h.hit.margin
    have hm := g.margin
    have hC := h.actual.control.pos.le
    have hL := coeffLip_nonneg hH T
    have hP := (gain_nonneg hH T).trans (gain_le_pairLip hH hT)
    have hF := factor_nonneg hC T
    have hO : 0 ≤ originalLip H T m ν := by
      unfold originalLip durationLip sectionCoeff sectionPair initialLip rootLip
      positivity
    exact ht.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (p.freq _ hi) hO) hD).trans he)


/-- This version allows the frozen offset b = β + X(0), even when
the actual and ideal nominal energies also differ. -/
theorem Slots.ideal_pair {b : ℝ} (a : Slots i α ω χ s)
    (h : Meeting (B ∪ A) A β b H T r W ρ d η x v y w l.val τ u κ ν t S ε)
    (hx : ∀ j, s j < 1 → (x (α j).val 0,v (α j).val 0) = z j)
    (hy : ∀ j, s j < 1 → (y (α j).val 0,w (α j).val 0) = z j)
    (hc : stoppedError (ceiling H) T ν * ε ≤ δ)
    (he : externalLip (ceiling H) T ν * ε ≤ δ) :
    ObservedPair s z (readSlots ω (sample A x v t)) (readSlots ω (sample A y w S)) δ := by
  constructor
  · intro j
    have hh := (readSlots_le ω _).trans (h.output.trans hc)
    rw [← readSlots_sub] at hh
    exact (norm_le_pi_norm _ j).trans hh
  · intro j hj
    have hi := (α j).property
    have hI : (α j).val ∈ B ∪ A := Finset.subset_union_right hi
    obtain ⟨k,hk,_⟩ := exists_ratio (h.actual.damp _ hI) (h.actual.shear _ hI)
    have hf := h.actual.original hI hk h.hit.mem
    have hg := h.ideal.original (k := 0) hi (by simp) h.refHit.mem
    rw [hx _ hj] at hf
    rw [hy _ hj] at hg
    rw [readSlots,readSlots,← a.same _ hj]
    exact ⟨_,_,hf,hg,(h.external hi hk).trans he⟩


theorem Slots.frozen_pair {b : ℝ} (a : Slots i α ω χ s)
    (p : Band B A β H T r W L ρ d η)
    (h : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l (χ z) t S)
    (hy : Bounded A b H T 0 0 η 0 Y U)
    (hs : Hit T τ u κ ν (η l.val) (Y l.val) (U l.val) S')
    (hb : b = stiffness B β x 0)
    (hz : ∀ j ∈ A, Y j 0 = x j 0 ∧ U j 0 = v j 0)
    (hc : stoppedError (ceiling H) T ν * (freezeFactor H T * r) ≤ δ)
    (he : externalLip (ceiling H) T ν * (freezeFactor H T * r) ≤ δ) :
    ObservedPair s z (readSlots ω (sample A x v t)) (readSlots ω (sample A Y U S')) δ := by
  have hu := meet_frozen (l := l) h.actual hy p h.hit hs hb hz
  refine a.ideal_pair hu (fun j _ => (a.input h.toStartAt j).1) ?_ hc he
  intro j _
  have hh := hz _ (α j).property
  rw [hh.1,hh.2]
  exact (a.input h.toStartAt j).1

end Kirchhoff.Unified.Arc
