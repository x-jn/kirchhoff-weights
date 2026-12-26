module

public import Damping.ArcsUniform
public import Damping.ArcsLink

@[expose] public section

/-!
# The stopped comparison at the actual entry parameter

The ideal arc constructed here uses β + X(0) and the active energy
at entry. Its initial pairs agree exactly with the active part of the
actual solution. The common reference window fixes its terminal mark.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff

variable {ι : Type*} [DecidableEq ι]

structure FrozenAt (B A : Finset ι) (β H T r : ℝ) (W ρ d η : ι → ℝ)
    (x v y w : ι → ℝ → ℝ) (l : ι) (τ u κ ν t s : ℝ) : Prop
    extends Meeting (B ∪ A) A β (stiffness B β x 0) H T r W ρ d η
      x v y w l τ u κ ν t s (freezeFactor H T * r) where
  initial : ∀ j ∈ A, y j 0 = x j 0 ∧ w j 0 = v j 0
  energy : Arcs.energy A (stiffness B β x 0) y w 0 = activeEnergy (B ∪ A) B β x v 0

variable {B A : Finset ι} {β H T r E E' σ m ε D τ u κ ν δ t s : ℝ}
  {W L ρ d η : ι → ℝ} {P Q x v y w f g Y U : ι → ℝ → ℝ}
  {i l : A} {a b : Modal.Mark.Chart ↥A}

omit [DecidableEq ι] in
theorem sample_same (he : ∀ j ∈ A, y j 0 = x j 0 ∧ w j 0 = v j 0) :
    sample A y w 0 = sample A x v 0 :=
  Prod.ext (funext fun j => (he j.val j.property).1)
    (funext fun j => (he j.val j.property).2)


theorem Reference.frozen (h : Reference A β H T E σ m τ u κ ν η f g i l b)
    (p : Band B A β H T r W L ρ d η)
    (v₀ : Slice B W β H T r E E' σ m ε P Q)
    (o : Room β E m H T ε D u ν)
    (hd : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D)
    (z : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l a t s)
    (hb : stiffness B β x 0 ≤ H) :
    ∃ Y U S, FrozenAt B A β H T r W ρ d η x v Y U l.val τ u κ ν t S := by
  obtain ⟨Y,U,h₀,hY,he,_,hi,hf⟩ :=
    z.actual.frozen p.disjoint p.card hb p.slow p.freq p.approx p.damp p.ideal p.square
  obtain ⟨hr,hx,_⟩ := v₀.bounds p
  have hε := p.window.scale.trans hr
  have hX : |stiffness B β x 0 - β| ≤ ε := by
    rw [stiffness,add_sub_cancel_left,(fixed_masses z.fixed).1]
    exact hx
  have hS := (h.initial_gap p v₀ o hd z.toStartAt).1
  rw [← sample_same h₀] at hS
  have hF := mul_nonneg (zero_le_one.trans (freezeFactor_ge H p.window.time)) hε
  have hA := (norm_nonneg _).trans hS
  have hB : ε ≤ alignSize β E m H T ε D :=
    (le_add_of_nonneg_left hA).trans (le_add_of_nonneg_right hF)
  have hC : entrySize β E m * (ε + D) ≤ alignSize β E m H T ε D :=
    (le_add_of_nonneg_right hε).trans (le_add_of_nonneg_right hF)

  have hc := ideal_aligned (hX.trans hB) (hε.trans hB)
    (sample_deviation (hS.trans hC)) η T
  obtain ⟨S,hS',_⟩ := hc.hit hi (h.ideal.ideal_active p.card) l.property
    h.gate h.zero h.speed h.width o.small o.speed
  exact ⟨Y,U,S,⟨⟨z.actual,hY,Finset.subset_union_right,p.card,p.freq,l.property,
    z.hit,hS',hf⟩,h₀,he⟩⟩

theorem Near.frozen (h : Near B A W P Q E E' r δ i a b)
    (p : Band B A β H T r W L ρ d η) (hσ : |σ| = 1) (hE : 0 ≤ E) (hm : 0 < m)
    (hδ : Radius β E m H T u ν δ)
    (h₀ : Reference A β H T E σ m τ u κ ν η f g i l b)
    (z : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l a t s)
    (hb : β + δ ≤ H) :
    ∃ Y U S, FrozenAt B A β H T r W ρ d η x v Y U l.val τ u κ ν t S := by
  refine h₀.frozen p (h.slice p hσ hE hm hδ) (h.room p hδ)
    (fun j hj => (h.active _ hj).trans (by linarith [hδ.pos])) z ?_
  rw [stiffness,(fixed_masses z.fixed).1]
  have hP := (le_add_of_nonneg_right (mass_nonneg B Q 0)).trans (quadratic_mass p.lower P Q)
  exact (add_le_add le_rfl (hP.trans (h.quadratic_le p.lower hδ.one))).trans hb


theorem FrozenAt.model
    (h : FrozenAt B A β H T r W ρ d η x v Y U l.val τ u κ ν t s)
    (z : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a)
    (he : Arcs.energy (B ∪ A) β x v 0 = E') :
    sample A Y U 0 = start i σ (stiffness B β x 0)
      (activeEnergy (B ∪ A) B β x v 0) a := by
  obtain ⟨hx,hv⟩ := fixed_masses z.fixed
  rw [sample_same h.initial,z.lift,sectionLift_parameter,stiffness,activeEnergy,hx,hv,he]

theorem FrozenAt.output
    (h : FrozenAt B A β H T r W ρ d η x v Y U l.val τ u κ ν t s) :
    ‖sample A x v t - sample A Y U s‖ ≤
      stoppedError (ceiling H) T ν * freezeFactor H T * r :=
  h.toMeeting.output.trans_eq (mul_assoc _ _ _).symm

theorem FrozenAt.external
    (h : FrozenAt B A β H T r W ρ d η x v Y U l.val τ u κ ν t s)
    {j : ι} (hj : j ∈ A) {k : ℝ} (hk : d j = ρ j * k) :
    ‖Oop k (curve (B ∪ A) β T x) (ρ j) t -
      Oop 0 (curve A (stiffness B β x 0) T Y) (η j) s‖ ≤
      externalLip (ceiling H) T ν * freezeFactor H T * r :=
  (h.toMeeting.external hj hk).trans_eq (mul_assoc _ _ _).symm

end Damping.Arcs
