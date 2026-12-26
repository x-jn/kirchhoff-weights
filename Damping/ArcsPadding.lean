module

public import Damping.ArcsUniform

@[expose] public section

/-!
# Changing the finite support by zero pairs

The same representative of a trajectory can be used on larger
finite supports. Its coefficient on the clipped interval, parameter,
energy and dissipation are unchanged. This permits two states in a
comparison to use the union of their supports.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff

variable {ι : Type*} {I J A B B' : Finset ι}
  {β H T r E E' σ τ u κ ν δ t s : ℝ}
  {W ρ d η : ι → ℝ} {P Q x v y w : ι → ℝ → ℝ}

structure Pad (I J : Finset ι) (x v : ι → ℝ → ℝ) : Prop where
  subset : I ⊆ J
  zero : ∀ i ∈ J, i ∉ I → x i = 0 ∧ v i = 0

theorem Pad.massX (h : Pad I J x v) (t : ℝ) : mass J x t = mass I x t :=
  mass_pad h.subset (fun i hi ho => (h.zero i hi ho).1) t

theorem Pad.massV (h : Pad I J x v) (t : ℝ) : mass J v t = mass I v t :=
  mass_pad h.subset (fun i hi ho => (h.zero i hi ho).2) t

theorem Pad.stiffness (h : Pad I J x v) (β : ℝ) :
    Arcs.stiffness J β x = Arcs.stiffness I β x := by
  funext t
  rw [Arcs.stiffness,h.massX,Arcs.stiffness]

theorem Pad.curve (h : Pad I J x v) (β T : ℝ) :
    Arcs.curve J β T x = Arcs.curve I β T x := by rw [Arcs.curve,h.stiffness,Arcs.curve]

theorem Pad.energy (h : Pad I J x v) (β t : ℝ) :
    Arcs.energy J β x v t = Arcs.energy I β x v t := by
  rw [Arcs.energy,h.massV,h.massX,Arcs.energy]

theorem Pad.rate (h : Pad I J x v) (d : ι → ℝ) :
    Arcs.rate J d v = Arcs.rate I d v := by
  funext t
  unfold Arcs.rate
  congr 1
  symm
  exact Finset.sum_subset h.subset fun i hi ho => by simp [(h.zero i hi ho).2]


theorem Pad.loss (h : Pad I J x v) (d : ι → ℝ) (t s : ℝ) :
    Arcs.loss J d v t s = Arcs.loss I d v t s := by
  rw [Arcs.loss,h.rate,Arcs.loss]

theorem Pad.weighted (h : Pad I J x v) (β : ℝ) (W : ι → ℝ) (t : ℝ) :
    Arcs.weighted J β W x v t = Arcs.weighted I β W x v t := by
  unfold Arcs.weighted
  rw [h.stiffness]
  symm
  exact Finset.sum_subset h.subset fun i hi ho => by
    simp [(h.zero i hi ho).1,(h.zero i hi ho).2]

theorem Pad.bounded (h : Pad I J x v) (hw : Window J β H T r W ρ d)
    (hx : Bounded I β H T r W ρ d x v) : Bounded J β H T r W ρ d x v :=
  ⟨hw, hx.sol.pad h.subset h.zero, (h.energy _ _).trans_le hx.initial,
    by rw [h.weighted]; exact hx.passive⟩

theorem Pad.parameter (h : Pad I J x v) (hp : Pad B B' x v) (β t : ℝ) :
    Arcs.parameter J B' β x v t = Arcs.parameter I B β x v t := by
  simp only [Arcs.parameter,activeEnergy,h.energy,hp.massV,hp.massX,hp.stiffness]

theorem Pad.quadratic (h : Pad I J x v) (W : ι → ℝ) :
    Arcs.quadratic J W x v = Arcs.quadratic I W x v := by
  symm
  exact Finset.sum_subset h.subset fun i hi ho => by
    simp [(h.zero i hi ho).1,(h.zero i hi ho).2]


variable [DecidableEq ι]

theorem Pad.union (h : Pad B B' x v) (A : Finset ι) :
    Pad (B ∪ A) (B' ∪ A) x v := by
  refine ⟨Finset.union_subset_union h.subset (Finset.Subset.refl A),?_⟩
  intro j hj ho
  rcases Finset.mem_union.mp hj with hb|ha
  · exact h.zero _ hb (fun h' => ho (Finset.subset_union_left h'))
  · exact (ho (Finset.subset_union_right ha)).elim

theorem pad_passive (hB : B ⊆ B') (ha : Disjoint B' A)
    (hz : ∀ j ∉ B ∪ A, x j = 0 ∧ v j = 0) : Pad B B' x v := by
  refine ⟨hB,?_⟩
  intro j hj ho
  exact hz j fun h => (Finset.mem_union.mp h).elim ho (Finset.disjoint_left.mp ha hj)

variable {i l : A} {a b : Modal.Mark.Chart ↥A}

omit [DecidableEq ι] in
theorem Near.pad (h : Near B A W P Q E E' r δ i a b) (hp : Pad B B' P Q) :
    Near B' A W P Q E E' r δ i a b :=
  ⟨h.rate,h.energy,(hp.quadratic _).trans_le h.moment,h.active⟩

theorem StoppedAt.pad (h : StoppedAt B A β H T r E E' σ τ u κ ν
    W ρ d η P Q x v y w i l a t s)
    (hw : Window (B' ∪ A) β H T r W ρ d)
    (hp : Pad B B' P Q) (hx : Pad B B' x v) :
    StoppedAt B' A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l a t s := by
  refine ⟨⟨(hx.union A).bounded hw h.actual,h.ideal,?_,?_,h.model⟩,h.hit,h.refHit⟩
  · intro j hj
    by_cases hB : j ∈ B
    · exact h.fixed _ hB
    obtain ⟨h₁,h₂⟩ := hx.zero _ hj hB
    obtain ⟨h₃,h₄⟩ := hp.zero _ hj hB
    simp [h₁,h₂,h₃,h₄]
  · rw [hp.massX,hp.massV]
    exact h.lift

end Damping.Arcs
