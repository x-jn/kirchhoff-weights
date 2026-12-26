module

public import Damping.ArcsEntry

@[expose] public section

/-!
# Launching actual and reference solutions from one active chart

Passive coordinates and the actual total energy are fixed. This is
the slice on which derivatives in the active chart are taken. All
estimates are uniform over the chosen finite passive support.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Gevrey.EventDiff (passive_small)

variable {ι : Type*} [DecidableEq ι]

/-- Shared quantitative hypotheses for the finite equations. -/
structure Band (B A : Finset ι) (β H T r : ℝ) (W L ρ d η : ι → ℝ) : Prop where
  disjoint : Disjoint B A
  card : A.card ≤ 3
  window : Window (B ∪ A) β H T r W ρ d
  weight : Scale (B ∪ A) H r W ρ d L
  active : ∀ i ∈ A, L i = 1
  zero : ∀ i ∈ A, W i = 0
  lower : ∀ i ∈ B, 1 ≤ W i
  approx : ∀ i ∈ A, |ρ i - η i| ≤ r
  slow : ∀ i ∈ B, |ρ i| ≤ H * r * W i
  ideal : ∀ i ∈ A, |η i| ≤ H
  square : ∀ i ∈ A, η i ^ 2 ≤ H

/-- P and Q are only read at time zero on B. -/
structure Slice (B : Finset ι) (W : ι → ℝ) (β H T r E E' σ m ε : ℝ)
    (P Q : ι → ℝ → ℝ) : Prop where
  sign : |σ| = 1
  reference : 0 ≤ E
  margin : 0 < m
  ideal : E ≤ H
  actual : E' ≤ H
  passive : boost H T * (ceiling H * quadratic B W P Q) ≤ 1
  error : inputError B W P Q r E E' ≤ ε
  one : ε ≤ 1
  small : (β+E+3)*ε ≤ m^2/2

structure StartAt (B A : Finset ι) (β H T r E E' σ : ℝ) (W ρ d η : ι → ℝ)
    (P Q x v y w : ι → ℝ → ℝ) (i : A) (a : Modal.Mark.Chart ↥A) : Prop where
  actual : Bounded (B ∪ A) β H T r W ρ d x v
  ideal : Bounded A β H T 0 0 η 0 y w
  fixed : ∀ j ∈ B, x j 0 = P j 0 ∧ v j 0 = Q j 0
  lift : sample A x v 0 = sectionLift i σ β E' (mass B P 0) (mass B Q 0) a
  model : sample A y w 0 = start i σ β E a


variable {B A : Finset ι} {β H T r E E' σ m ε D : ℝ} {W L ρ d η : ι → ℝ}
  {P Q x v y w X V Y U : ι → ℝ → ℝ} {i : A} {a b : Modal.Mark.Chart ↥A}

omit [DecidableEq ι] in
theorem sample_energy (A : Finset ι) (x v : ι → ℝ → ℝ) (β t : ℝ) :
    Modal.energy β (sample A x v t) = energy A β x v t := by
  unfold Modal.energy energy potential mass
  have hs (f : ι → ℝ → ℝ) :
      (∑ j : A, f j.val t ^ 2) = ∑ j ∈ A, f j t ^ 2 :=
    Finset.sum_coe_sort A (fun j => f j t ^ 2)
  simp only [sample, hs x, hs v, add_assoc]

theorem Slice.bounds (s : Slice B W β H T r E E' σ m ε P Q)
    (p : Band B A β H T r W L ρ d η) :
    r ≤ ε ∧ |mass B P 0| ≤ ε ∧ |mass B Q 0 + (E-E')| ≤ ε :=
  inputError_bounds p.lower p.window.scale s.error

theorem Slice.available (s : Slice B W β H T r E E' σ m ε P Q)
    (p : Band B A β H T r W L ρ d η)
    (hm : m^2 ≤ Modal.Mark.margin β E 0 0 i a) :
    m^2/2 ≤ Modal.Mark.margin β E' (-(mass B P 0)) (-(mass B Q 0)) i a := by
  obtain ⟨_,hx,hv⟩ := s.bounds p
  have hh := passive_small p.window.beta.le s.reference ((sq_nonneg m).trans hm) hx hv s.one
  rw [show Modal.Mark.margin β E (-(mass B P 0)) (-(mass B Q 0 + (E-E'))) i a =
    Modal.Mark.margin β E' (-(mass B P 0)) (-(mass B Q 0)) i a by
    unfold Modal.Mark.margin; dsimp only; ring] at hh
  linarith only [s.small, hm, (abs_le.mp hh).1]

theorem Slice.positive (s : Slice B W β H T r E E' σ m ε P Q)
    (p : Band B A β H T r W L ρ d η)
    (hm : m^2 ≤ Modal.Mark.margin β E 0 0 i a) :
    0 < Modal.Mark.margin β E' (-(mass B P 0)) (-(mass B Q 0)) i a :=
  (half_pos (sq_pos_of_pos s.margin)).trans_le (s.available p hm)

theorem Slice.shifted (s : Slice B W β H T r E E' σ m ε P Q)
    (p : Band B A β H T r W L ρ d η)
    (hm : m^2 ≤ Modal.Mark.margin β E 0 0 i a) :
    0 < Modal.Mark.margin (β+mass B P 0)
      (E'-mass B Q 0-potential β (mass B P 0)) 0 0 i a := by
  have he : Modal.Mark.margin β E' (-(mass B P 0)) (-(mass B Q 0)) i a =
      Modal.Mark.margin (β+mass B P 0)
        (E'-mass B Q 0-potential β (mass B P 0)) 0 0 i a := by
    unfold Modal.Mark.margin potential
    dsimp only
    ring
  exact (s.positive p hm).trans_eq he


theorem support_sample (hBA : Disjoint B A) (hβ : 0 < β) (ρ d : ι → ℝ)
    (hd : ∀ j ∈ B ∪ A, 0 ≤ d j) (P Q : ι → ℝ → ℝ) (z : Modal.State ↥A) (T : ℝ) :
    ∃ x v : ι → ℝ → ℝ, IsArc (B ∪ A) β ρ d x v (Icc 0 T) ∧
      (∀ j ∈ B, x j 0 = P j 0 ∧ v j 0 = Q j 0) ∧ sample A x v 0 = z ∧
      ∀ j ∉ B ∪ A, x j = 0 ∧ v j = 0 := by
  let F (f : A → ℝ) (g : ι → ℝ → ℝ) (j : ι) := if h : j ∈ A then f ⟨j,h⟩ else g j 0
  obtain ⟨x,v,hi,hn,hs,_⟩ := support_exists (B ∪ A) hβ ρ d hd (F z.1 P) (F z.2 Q) T
  refine ⟨x,v,hs,?_,?_,hn⟩
  · intro j hj
    have hna := Finset.disjoint_left.mp hBA hj
    simpa only [F, dite_eq_right hna] using hi j (Finset.subset_union_left hj)
  · apply Prod.ext <;> funext j
    · simpa only [sample, F, dite_eq_left j.property] using
        (hi j.val (Finset.subset_union_right j.property)).1
    · simpa only [sample, F, dite_eq_left j.property] using
        (hi j.val (Finset.subset_union_right j.property)).2

omit [DecidableEq ι] in
theorem fixed_masses (hf : ∀ j ∈ B, x j 0 = P j 0 ∧ v j 0 = Q j 0) :
    mass B x 0 = mass B P 0 ∧ mass B v 0 = mass B Q 0 :=
  ⟨Finset.sum_congr rfl fun j hj => by rw [(hf j hj).1],
    Finset.sum_congr rfl fun j hj => by rw [(hf j hj).2]⟩

omit [DecidableEq ι] in
theorem fixed_quadratic (hf : ∀ j ∈ B, x j 0 = P j 0 ∧ v j 0 = Q j 0) (W : ι → ℝ) :
    quadratic B W x v = quadratic B W P Q :=
  Finset.sum_congr rfl fun j hj => by rw [(hf j hj).1, (hf j hj).2]

theorem Band.quadratic_eq (p : Band B A β H T r W L ρ d η)
    (hf : ∀ j ∈ B, x j 0 = P j 0 ∧ v j 0 = Q j 0) :
    quadratic (B ∪ A) W x v = quadratic B W P Q := by
  have hz : quadratic A W x v = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [p.zero _ hj,zero_mul]
  rw [← fixed_quadratic hf W, quadratic, Finset.sum_union p.disjoint]
  exact (congrArg (quadratic B W x v + ·) hz).trans (add_zero _)


theorem Slice.energy_eq (s : Slice B W β H T r E E' σ m ε P Q)
    (p : Band B A β H T r W L ρ d η)
    (hm : m^2 ≤ Modal.Mark.margin β E 0 0 i a)
    (hf : ∀ j ∈ B, x j 0 = P j 0 ∧ v j 0 = Q j 0)
    (hl : sample A x v 0 = sectionLift i σ β E' (mass B P 0) (mass B Q 0) a) :
    energy (B ∪ A) β x v 0 = E' := by
  obtain ⟨hx,hv⟩ := fixed_masses hf
  have he := activeEnergy_eq p.disjoint β x v 0
  rw [← sample_energy, hl, sectionLift_parameter, activeEnergy, stiffness, hx, hv,
    start_energy s.sign (s.shifted p hm).le] at he
  linarith only [he]

theorem Slice.launch (s : Slice B W β H T r E E' σ m ε P Q)
    (p : Band B A β H T r W L ρ d η)
    (hm : m^2 ≤ Modal.Mark.margin β E 0 0 i a) :
    ∃ x v y w, StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a ∧
      energy (B ∪ A) β x v 0 = E' ∧ energy A β y w 0 = E ∧
      (∀ j ∉ B ∪ A, x j = 0 ∧ v j = 0) ∧ (∀ j ∉ A, y j = 0 ∧ w j = 0) := by
  obtain ⟨x,v,h,hf,hl,hz⟩ := support_sample p.disjoint p.window.beta ρ d p.window.damp P Q
    (sectionLift i σ β E' (mass B P 0) (mass B Q 0) a) T
  obtain ⟨y,w,hy,_,hw,hn⟩ := support_sample (B := ∅) (A := A) (by simp) p.window.beta
    η 0 (by simp) P Q (start i σ β E a) T
  rw [Finset.empty_union] at hy hn
  have he := s.energy_eq p hm hf hl
  have hg : energy A β y w 0 = E := by
    rw [← sample_energy, hw]
    exact start_energy s.sign ((sq_nonneg m).trans hm)
  refine ⟨x,v,y,w,⟨p.window.bounded h (he.trans_le s.actual) ?_,
    ideal_bounded p.window.one p.window.time p.window.beta p.window.upper
      p.window.lower p.ideal p.square hy (hg.trans_le s.ideal), hf,hl,hw⟩,he,hg,hz,hn⟩
  change boost H T * (ceiling H * quadratic (B ∪ A) W x v) ≤ 1
  rw [p.quadratic_eq hf]
  exact s.passive


theorem StartAt.frame (h : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a)
    (h' : StartAt B A β H T r E E' σ W ρ d η P Q X V Y U i b)
    (p : Band B A β H T r W L ρ d η) :
    Frame B A β H T r W L ρ d η x v X V y w Y U :=
  ⟨p.disjoint,p.card,h.actual,h'.actual,h.ideal,h'.ideal,p.weight,p.active,p.approx,p.slow,
    fun j hj => ⟨(h.fixed j hj).1.trans (h'.fixed j hj).1.symm,
      (h.fixed j hj).2.trans (h'.fixed j hj).2.symm⟩⟩

theorem StartAt.signed (h : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a)
    (h' : StartAt B A β H T r E E' σ W ρ d η P Q X V Y U i b)
    (p : Band B A β H T r W L ρ d η) (s : Slice B W β H T r E E' σ m ε P Q)
    (ha : m^2 ≤ Modal.Mark.margin β E 0 0 i a)
    (hb : m^2 ≤ Modal.Mark.margin β E 0 0 i b)
    (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D) :
    SignedEntry B A W β E E' r σ m ε D x v X V y w Y U i a b := by
  obtain ⟨hx,hv⟩ := fixed_masses h.fixed
  obtain ⟨hX,hV⟩ := fixed_masses h'.fixed
  refine ⟨p.lower,s.sign,s.reference,s.margin,hD,hd,ha,hb,?_,s.one,s.small,
    ?_,?_,h.model,h'.model⟩
  · rw [inputError, fixed_quadratic h.fixed]
    exact s.error
  · rw [hx,hv]
    exact h.lift
  · rw [hX,hV]
    exact h'.lift

end Damping.Arcs
