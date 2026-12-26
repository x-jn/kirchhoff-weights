module

public import Damping.ArcsFrozenStop

@[expose] public section

/-!
# Uniqueness on the prescribed section

Trajectories are compared only on their physical support and on the
common time interval. Two arbitrary zero extensions outside those
sets need not agree as functions.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff

variable {ι : Type*} {I A B : Finset ι}
  {β H T r E E' σ τ u κ ν t s t' s' : ℝ}
  {W ρ d η : ι → ℝ} {P Q x v y w X V Y U : ι → ℝ → ℝ}

def Agree (I : Finset ι) (T : ℝ) (x v X V : ι → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ j ∈ I, x j t = X j t ∧ v j t = V j t

theorem Bounded.agree (h : Bounded I β H T r W ρ d x v)
    (h' : Bounded I β H T r W ρ d X V)
    (hs : ∀ j ∈ I, x j 0 = X j 0 ∧ v j 0 = V j 0) :
    Agree I T x v X V := by
  obtain ⟨f,g,_,_,_,hu⟩ := support_exists I h.beta ρ d h.damp
    (fun j => x j 0) (fun j => v j 0) T
  intro t ht j hj
  have ha := hu x v (fun _ _ => ⟨rfl,rfl⟩) h.sol _ ht _ hj
  have hb := hu X V (fun j hj => ⟨(hs j hj).1.symm,(hs j hj).2.symm⟩) h'.sol _ ht _ hj
  exact ⟨ha.1.symm.trans hb.1, ha.2.symm.trans hb.2⟩

theorem sample_zero_eq (h : sample I x v 0 = sample I X V 0) (j : ι) (hj : j ∈ I) :
    x j 0 = X j 0 ∧ v j 0 = V j 0 :=
  ⟨congrArg (fun z : Modal.State ↥I => z.1 ⟨j,hj⟩) h,
    congrArg (fun z : Modal.State ↥I => z.2 ⟨j,hj⟩) h⟩


theorem Agree.time (h : Agree I T x v X V) {j : ι} (hj : j ∈ I)
    (ht : Hit T τ u κ ν (ρ j) (x j) (v j) t)
    (ht' : Hit T τ u κ ν (ρ j) (X j) (V j) t') : t = t' :=
  ht'.unique t (Ioo_subset_Icc_self ht.arrival) ((h t ht.mem j hj).1.symm.trans ht.zero)

theorem Agree.sample (h : Agree I T x v X V) (hA : A ⊆ I) (ht : t ∈ Icc 0 T) :
    Arcs.sample A x v t = Arcs.sample A X V t :=
  Prod.ext (funext fun j => (h _ ht _ (hA j.property)).1)
    (funext fun j => (h _ ht _ (hA j.property)).2)

theorem Agree.curve (h : Agree I T x v X V) (hT : 0 ≤ T) (β : ℝ) :
    Arcs.curve I β T x = Arcs.curve I β T X := by
  funext t
  have hz : max 0 (min t T) ∈ Icc (0:ℝ) T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  unfold Arcs.curve extend stiffness
  exact congrArg (β + ·) (Finset.sum_congr rfl (fun j hj => by rw [(h _ hz j hj).1]))

variable [DecidableEq ι] {i l : A} {a : Modal.Mark.Chart ↥A}

theorem StoppedAt.unique
    (h : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l a t s)
    (h' : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q X V Y U i l a t' s') :
    t = t' ∧ s = s' ∧ Agree (B ∪ A) T x v X V ∧ Agree A T y w Y U := by
  have hi := h.ideal.agree h'.ideal (sample_zero_eq (h.model.trans h'.model.symm))
  have ha : Agree (B ∪ A) T x v X V := by
    apply h.actual.agree h'.actual
    intro j hj
    rcases Finset.mem_union.mp hj with hb|ha
    · exact ⟨(h.fixed j hb).1.trans (h'.fixed j hb).1.symm,
        (h.fixed j hb).2.trans (h'.fixed j hb).2.symm⟩
    · exact sample_zero_eq (h.lift.trans h'.lift.symm) _ ha
  exact ⟨ha.time (Finset.subset_union_right l.property) h.hit h'.hit,
    hi.time l.property h.refHit h'.refHit,ha,hi⟩


theorem FrozenAt.unique
    (h : FrozenAt B A β H T r W ρ d η x v y w l.val τ u κ ν t s)
    (h' : FrozenAt B A β H T r W ρ d η x v Y U l.val τ u κ ν t s') :
    s = s' ∧ Agree A T y w Y U := by
  have ha := h.ideal.agree h'.ideal
    (sample_zero_eq ((sample_same h.initial).trans (sample_same h'.initial).symm))
  exact ⟨ha.time l.property h.refHit h'.refHit, ha⟩

end Damping.Arcs
