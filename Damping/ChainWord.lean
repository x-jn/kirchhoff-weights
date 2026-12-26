module

public import Damping.ChainMatrix
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# The detuned Wronskian over words

An arc contributes its matrix and the two Wronskian integrals of its
columns. Keeping these integrals through multiplication avoids division
by the detuning. At resonance the shear and the first integral are
additive, even on a word which is not closed.
-/

noncomputable section
namespace Damping.Chain

open Filter Matrix
open scoped Topology

abbrev Packet := Mat × Pair

namespace Packet

def valid (d : ℝ) (P : Packet) : Prop :=
  P.1.det = 1 ∧ P.1 1 0 = d * P.2.1 ∧ P.1 1 1 = 1 + d * P.2.2

def nominal (C D : ℝ) (P : Packet) : Prop :=
  P.1 0 0 = 1 ∧ P.1 0 1 = -C ∧ P.1 1 0 = 0 ∧ P.1 1 1 = 1 ∧ P.2.1 = D

def test (d : ℝ) (P : Packet) : Prop :=
  0 < P.1 0 0 ∧ 0 < P.1 0 1 ∧ 0 < P.1 1 1 ∧ 0 < P.2.1 ∧
    0 < P.1 0 1 * P.2.1 + d * P.2.2 ^ 2

theorem test_of_nominal {P : Packet} {C D : ℝ}
    (h : nominal C D P) (hc : C < 0) (hd : 0 < D) : test 0 P := by
  obtain ⟨ha,hb,_,he,hu⟩ := h
  rw [test, ha, hb, he, hu, zero_mul, add_zero]
  exact ⟨zero_lt_one, neg_pos.mpr hc, zero_lt_one, hd, mul_pos (neg_pos.mpr hc) hd⟩

theorem pos_of_test {P : Packet} {d : ℝ} (hv : valid d P) (ht : test d P)
    (hd : 0 < d) : Positive P.1 :=
  positive_detuning hv.2.1 hd ht.2.2.2.1 ht.1 ht.2.1 ht.2.2.1

theorem elliptic_of_test {P : Packet} {d : ℝ} (hv : valid d P) (ht : test d P)
    (hd : d < 0) : |P.1.trace| < 2 ∧ |(P.1*P.1).trace| < 2 :=
  negative_detuning hv.1 hv.2.1 hv.2.2 hd ht.2.2.2.2 ht.1 ht.2.2.1

def id : Packet := (1, 0)

/-- Chronological concatenation. First P, then Q. -/
def join (P Q : Packet) : Packet :=
  (Q.1 * P.1,
   P.2.1 + Q.2.1 * P.1 0 0 + Q.2.2 * P.1 1 0,
   P.2.2 + Q.2.1 * P.1 0 1 + Q.2.2 * P.1 1 1)

@[simp] theorem valid_id (d : ℝ) : valid d id := by simp [valid,id]

theorem valid_join {P Q : Packet} {d : ℝ} (hP : valid d P) (hQ : valid d Q) :
    valid d (join P Q) := by
  rcases hP with ⟨dp,up,vp⟩
  rcases hQ with ⟨dq,uq,vq⟩
  refine ⟨by simp [join, dp, dq], ?_, ?_⟩
  · simp only [join, Matrix.mul_apply, Fin.sum_univ_two, up, uq, vq]
    ring
  · simp only [join, Matrix.mul_apply, Fin.sum_univ_two, vp, uq, vq]
    ring

theorem nominal_join {P Q : Packet} {C D C' D' : ℝ}
    (hP : nominal C D P) (hQ : nominal C' D' Q) :
    nominal (C+C') (D+D') (join P Q) := by
  rcases hP with ⟨a,b,c,d,u⟩
  rcases hQ with ⟨a',b',c',d',u'⟩
  simp [nominal, join, Matrix.mul_apply, Fin.sum_univ_two, a,b,c,d,u,a',b',c',d',u', add_comm]

def word {ι : Type*} (P : ι → Packet) : List ι → Packet
  | [] => id
  | i :: is => join (P i) (word P is)

theorem word_valid {ι : Type*} {P : ι → Packet} {d : ℝ} {l : List ι}
    (h : ∀ i ∈ l, valid d (P i)) : valid d (word P l) := by
  induction l with
  | nil => exact valid_id d
  | cons i is ih =>
    exact valid_join (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem word_nominal {ι : Type*} {P : ι → Packet} {C D : ι → ℝ} {l : List ι}
    (h : ∀ i ∈ l, nominal (C i) (D i) (P i)) :
    nominal (l.map C).sum (l.map D).sum (word P l) := by
  induction l with
  | nil => simp [word, nominal, id]
  | cons i is ih =>
    simp only [word, List.map_cons, List.sum_cons]
    exact nominal_join (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem word_move {ι : Type*} (P : ι → Packet) (l : List ι) (z : Pair) :
    move (word P l).1 z = l.foldl (fun x i => move (P i).1 x) z := by
  induction l generalizing z with
  | nil => simp [word,id]
  | cons i is ih => simp [word, join, move_mul, ih]

theorem continuous_join : Continuous (fun p : Packet × Packet => join p.1 p.2) := by
  unfold join
  have hc : Continuous (fun p : Packet × Packet => p.1.1) := continuous_fst.fst
  exact (continuous_snd.fst.mul hc).prodMk
    (((continuous_fst.snd.fst.add (continuous_snd.snd.fst.mul (hc.matrix_elem 0 0))).add
      (continuous_snd.snd.snd.mul (hc.matrix_elem 1 0))).prodMk
    ((continuous_fst.snd.snd.add (continuous_snd.snd.fst.mul (hc.matrix_elem 0 1))).add
      (continuous_snd.snd.snd.mul (hc.matrix_elem 1 1))))

theorem continuousAt_word {ι X : Type*} [TopologicalSpace X] {x : X}
    {P : X → ι → Packet} {l : List ι}
    (hc : ∀ i ∈ l, ContinuousAt (fun a => P a i) x) :
    ContinuousAt (fun a => word (P a) l) x := by
  induction l with
  | nil => exact continuousAt_const
  | cons i is ih =>
    simp only [word]
    exact continuous_join.continuousAt.comp' (x := x)
      (f := fun a => (P a i, word (P a) is))
      ((hc i List.mem_cons_self).prodMk (ih fun j hj => hc j (List.mem_cons_of_mem _ hj)))

theorem test_open : IsOpen {p : ℝ × Packet | test p.1 p.2} := by
  have hc : Continuous (fun p : ℝ × Packet => p.2.1) := continuous_snd.fst
  have hu : Continuous (fun p : ℝ × Packet => p.2.2.1) := continuous_snd.snd.fst
  have hv : Continuous (fun p : ℝ × Packet => p.2.2.2) := continuous_snd.snd.snd
  have hz : Continuous (fun _ : ℝ × Packet => (0:ℝ)) := continuous_const
  exact (isOpen_lt hz (hc.matrix_elem 0 0)).inter
    ((isOpen_lt hz (hc.matrix_elem 0 1)).inter
      ((isOpen_lt hz (hc.matrix_elem 1 1)).inter
        ((isOpen_lt hz hu).inter
          (isOpen_lt hz
            (((hc.matrix_elem 0 1).mul hu).add (continuous_fst.mul (hv.pow 2)))))))

theorem test_near {X : Type*} [TopologicalSpace X] {x : X} {P : X → Packet}
    {d : X → ℝ} (hd : ContinuousAt d x) (hP : ContinuousAt P x)
    (ht : test (d x) (P x)) :
    ∀ᶠ z in 𝓝 x, test (d z) (P z) :=
  (hd.prodMk_nhds hP).eventually (test_open.eventually_mem ht)

end Packet
end Damping.Chain
