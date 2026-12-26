module

public import Damping.ArcsReference
public import Damping.ArcsCompare

@[expose] public section

/-!
# From signed inputs to the one-arc comparisons

The estimate at the fixed reference uses the actual total energy
and passive quadratic correction. Two actual inputs may instead have
different total energies and different passive pairs.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff

def referenceSize (β E m H T : ℝ) := (β+E+3)/m + 1 + freezeFactor H T

variable {ι : Type*} [DecidableEq ι]
  {B A : Finset ι} {β H T r E E' E'' σ m ε ε' D τ u κ ν t s t' s' : ℝ}
  {W L ρ d η : ι → ℝ} {P Q x v y w P' Q' X V Y U : ι → ℝ → ℝ}
  {i l : A} {a b : Modal.Mark.Chart ↥A}


theorem StartAt.other (h : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a)
    {j : A} (hj : j ≠ i) :
    (x j.val 0, v j.val 0) = a j ∧ (y j.val 0, w j.val 0) = a j := by
  have hh := congrArg (fun p : Modal.State ↥A => (p.1 j, p.2 j)) h.lift
  have hi := congrArg (fun p : Modal.State ↥A => (p.1 j, p.2 j)) h.model
  rw [sectionLift_parameter] at hh
  exact ⟨hh.trans (start_other _ _ _ _ hj), hi.trans (start_other _ _ _ _ hj)⟩

theorem StartAt.low (h : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a) :
    x i.val 0 = 0 ∧ v i.val 0 =
      σ * Real.sqrt (Modal.Mark.margin β E' (-(mass B P 0)) (-(mass B Q 0)) i a) := by
  have hh := congrArg (fun p : Modal.State ↥A => (p.1 i, p.2 i)) h.lift
  simpa [sample,sectionLift,orient,Gevrey.EventDiff.lift,Modal.Mark.restore] using hh

theorem Slice.root (s : Slice B W β H T r E E' σ m ε P Q)
    (p : Band B A β H T r W L ρ d η) (ha : m^2 ≤ Modal.Mark.margin β E 0 0 i a) :
    m/2 ≤ Real.sqrt (Modal.Mark.margin β E' (-(mass B P 0)) (-(mass B Q 0)) i a) := by
  exact (Real.le_sqrt (by linarith [s.margin]) (s.positive p ha).le).mpr
    ((by nlinarith [sq_nonneg m] : (m/2)^2 ≤ m^2/2).trans (s.available p ha))


theorem StartAt.section (h : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a)
    (h' : StartAt B A β H T r E E'' σ W ρ d η P' Q' X V Y U i b)
    (p : Band B A β H T r W L ρ d η)
    (s : Slice B W β H T r E E' σ m ε P Q)
    (s' : Slice B W β H T r E E'' σ m ε' P' Q')
    (ha : m^2 ≤ Modal.Mark.margin β E 0 0 i a)
    (hb : m^2 ≤ Modal.Mark.margin β E 0 0 i b)
    (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D) :
    OnSection B A L x v X V i.val m D := by
  refine ⟨p.disjoint,p.card,i.property,p.active,s.margin,h.low.1,h'.low.1,?_,hD,?_⟩
  · rw [h.low.2,h'.low.2,← mul_add,abs_mul,s.sign,one_mul]
    exact le_trans (by linarith only [s.root p ha, s'.root p hb]) (le_abs_self _)
  · intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    have hn : (⟨j,hj⟩ : A) ≠ i := fun he => hne (congrArg Subtype.val he)
    change ‖(x j 0, v j 0) - (X j 0, V j 0)‖ ≤ D
    exact (congrArg₂ (fun a b : ℝ × ℝ => ‖a-b‖) (h.other hn).1
      (h'.other hn).1).trans_le (hd _ hn)


theorem StartAt.delta (h : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a)
    (h' : StartAt B A β H T r E E'' σ W ρ d η P' Q' X V Y U i b)
    (p : Band B A β H T r W L ρ d η)
    (s : Slice B W β H T r E E' σ m ε P Q)
    (s' : Slice B W β H T r E E'' σ m ε' P' Q')
    (ha : m^2 ≤ Modal.Mark.margin β E 0 0 i a)
    (hb : m^2 ≤ Modal.Mark.margin β E 0 0 i b) (D : ℝ) :
    sectionDelta (B ∪ A) B β L x v X V D = D + |E'-E''| + distance B L P Q P' Q' := by
  rw [sectionDelta, s.energy_eq p ha h.fixed h.lift, s'.energy_eq p hb h'.fixed h'.lift]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro j hj
  rw [envelope,envelope,deviation,deviation,(h.fixed j hj).1,(h.fixed j hj).2,
    (h'.fixed j hj).1,(h'.fixed j hj).2]

theorem StoppedAt.meet (h : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η
    P Q x v y w i l a t s)
    (p : Band B A β H T r W L ρ d η)
    (v₀ : Slice B W β H T r E E' σ m ε P Q)
    (ha : m^2 ≤ Modal.Mark.margin β E 0 0 i a) :
    Meeting (B ∪ A) A β β H T r W ρ d η x v y w l.val τ u κ ν t s
      (referenceSize β E m H T * ε) := by
  obtain ⟨hr,hx,hv⟩ := v₀.bounds p
  have hp := h.toStartAt.frame h.toStartAt p
  refine ⟨h.actual,h.ideal,Finset.subset_union_right,p.card,hp.freq,
    l.property,h.hit,h.refHit,?_⟩
  have hs : ‖sample A x v 0 - sample A y w 0‖ ≤ (β+E+3)/m * ε := by
    rw [h.lift,h.model]
    exact sectionLift_small v₀.sign p.window.beta.le v₀.reference v₀.margin
      v₀.one v₀.small ha hx hv

  have hb : |stiffness B β x 0 - β| ≤ ε := by
    rw [stiffness, add_sub_cancel_left, (fixed_masses h.fixed).1]
    exact hx
  have he := h.actual.reference_aligned p.disjoint p.slow p.approx hp.damp
    ((norm_nonneg _).trans hs) (sample_deviation hs) β
  refine he.enlarge ?_
  rw [referenceSize,add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add le_rfl hb)
    (mul_le_mul_of_nonneg_left hr (zero_le_one.trans (freezeFactor_ge H p.window.time)))

/-- Comparison to the reference with the *actual* frozen shift.
At that shift the initial active data agree exactly. -/
theorem meet_frozen {b : ℝ}
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (hy : Bounded A b H T 0 0 η 0 y w)
    (p : Band B A β H T r W L ρ d η)
    (ht : Hit T τ u κ ν (ρ l.val) (x l.val) (v l.val) t)
    (hs : Hit T τ u κ ν (η l.val) (y l.val) (w l.val) s)
    (hb : b = stiffness B β x 0)
    (hz : ∀ j ∈ A, y j 0 = x j 0 ∧ w j 0 = v j 0) :
    Meeting (B ∪ A) A β b H T r W ρ d η x v y w l.val τ u κ ν t s
      (freezeFactor H T * r) := by
  subst b
  exact ⟨h,hy,Finset.subset_union_right,p.card,p.freq,l.property,ht,hs,
    h.freeze_aligned p.disjoint p.slow p.approx p.damp hz⟩

end Damping.Arcs
