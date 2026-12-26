module

public import Weights.InverseNetwork

@[expose] public section

/-!
# Temporal weights at common middles

In the final step of an edge the generation can change, and the ratio
of successive weights can then include the dilation. Keep the scale at
the penultimate node on that one endpoint copy. The enlarged ratio
moves to a boundary row, where a bounded factor is harmless.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse Set

variable {K : Type*} {M : ℕ} {m : Layout K (Fin M)}
    {w : Fin M → ℤ → ℝ} {L G : ℝ}

/-- The physical weights are specified only on the retained nodes.
L bounds both adjacent ratios in a generation. G bounds both ratios
on the step into a shared middle. In the application G = a L. -/
structure ItineraryWeight (m : Layout K (Fin M)) (w : Fin M → ℤ → ℝ) (L G : ℝ) : Prop where
  pos : ∀ e i, i ∈ Icc (-(m.left e:ℤ)) ((m.right e:ℤ)+1) → 0 < w e i
  step : ∀ e i, -(m.left e:ℤ) ≤ i → i < (m.right e:ℤ) →
    w e (i+1) ≤ L * w e i ∧ w e i ≤ L * w e (i+1)
  final : ∀ e, w e ((m.right e:ℤ)+1) ≤ G * w e (m.right e) ∧
    w e (m.right e) ≤ G * w e ((m.right e:ℤ)+1)
  shared : ∀ e f, f.val = e.val+1 → w e ((m.right e:ℤ)+1) = w f (-(m.left f:ℤ))

/-- The extended weight is constant outside the slice, with the last
copy carrying the weight of its predecessor. -/
def kept (m : Layout K (Fin M)) (w : Fin M → ℤ → ℝ) (e : Fin M) (i : ℤ) :=
  w e (max (-(m.left e:ℤ)) (min i (m.right e:ℤ)))

theorem kept_eq (w : Fin M → ℤ → ℝ) (e : Fin M) {i : ℤ}
    (hl : -(m.left e:ℤ) ≤ i) (hr : i ≤ (m.right e:ℤ)) :
    kept m w e i = w e i := by
  rw [kept,min_eq_left hr,max_eq_right hl]

@[simp] theorem kept_first (m : Layout K (Fin M)) (w : Fin M → ℤ → ℝ) (e : Fin M) :
    kept m w e (-(m.left e:ℤ)) = w e (-(m.left e:ℤ)) :=
  kept_eq _ _ le_rfl (by omega)

@[simp] theorem kept_last (m : Layout K (Fin M)) (w : Fin M → ℤ → ℝ) (e : Fin M) :
    kept m w e ((m.right e:ℤ)+1) = w e (m.right e) := by
  unfold kept
  rw [min_eq_right (by omega),max_eq_right (by omega)]

namespace ItineraryWeight

theorem kept_pos (hw : ItineraryWeight m w L G) (e : Fin M) (i : ℤ) :
    0 < kept m w e i :=
  hw.pos _ _ ⟨by omega,by omega⟩

theorem admissible (hw : ItineraryWeight m w L G) (hL : 1 ≤ L) (e : Fin M) :
    Admissible (kept m w e) L := by
  let f (i : ℤ) := max (-(m.left e:ℤ)) (min i (m.right e:ℤ))
  have he (i : ℤ) : w e (f (i+1)) ≤ L * w e (f i) ∧
      w e (f i) ≤ L * w e (f (i+1)) := by
    by_cases h : f (i+1) = f i
    · rw [h]
      have hh : w e (f i) ≤ L * w e (f i) :=
        le_mul_of_one_le_left (hw.kept_pos e i).le hL
      exact ⟨hh,hh⟩
    · rw [show f (i+1) = f i + 1 by unfold f at *; omega]
      exact hw.step e _ (by unfold f; omega) (by unfold f at *; omega)
  exact ⟨hw.kept_pos e,fun i => (he i).1,fun i => (he i).2⟩

theorem compare (hw : ItineraryWeight m w L G) (hG : 1 ≤ G) (e : Fin M)
    {i : ℤ} (hi : i ∈ Icc (-(m.left e:ℤ)) ((m.right e:ℤ)+1)) :
    w e i ≤ G * kept m w e i ∧ kept m w e i ≤ G * w e i := by
  by_cases h : i = (m.right e:ℤ)+1
  · rw [h,kept_last]
    exact hw.final e
  · rw [kept_eq w e hi.1 (by have := hi.2; omega)]
    have hb := le_mul_of_one_le_left (hw.pos e _ hi).le hG
    exact ⟨hb,hb⟩

/-- Ratio bound for each pair of reciprocal internal join rows. -/
theorem join (hw : ItineraryWeight m w L G) {e f : Fin M} (hf : f.val = e.val+1) :
    |kept m w f (-(m.left f:ℤ)) / kept m w e ((m.right e:ℤ)+1)| ≤ G ∧
    |kept m w e ((m.right e:ℤ)+1) / kept m w f (-(m.left f:ℤ))| ≤ G := by
  have hp := hw.kept_pos f (-(m.left f:ℤ))
  have hq := hw.kept_pos e ((m.right e:ℤ)+1)
  rw [abs_of_pos (div_pos hp hq), abs_of_pos (div_pos hq hp), div_le_iff₀ hq,
    div_le_iff₀ hp, kept_first, kept_last, ← hw.shared _ _ hf]
  exact hw.final e

/-- The right side of a recurrence uses the physical *source* scale.
At that source kept agrees with w, so the conversion to the retained
receiving scale costs only L. -/
theorem step_bound (hw : ItineraryWeight m w L G) (hL : 1 ≤ L)
    (e : Fin M) {i : ℤ} (hl : -(m.left e:ℤ) ≤ i) (hr : i < (m.right e:ℤ)+1) :
    w e i ≤ L * kept m w e (i+1) := by
  rw [← kept_eq w e hl (by omega)]
  exact (hw.admissible hL e).backward i

end ItineraryWeight

/-- Cumulative index of the first node of an edge. -/
def start (m : Layout K (Fin M)) (e : Fin M) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < e.val), (m.left k + 1 + m.right k)

def node (m : Layout K (Fin M)) (e : Fin M) (i : ℤ) : ℕ :=
  start m e + (i + (m.left e:ℤ)).toNat

@[simp] theorem node_first (m : Layout K (Fin M)) (e : Fin M) :
    node m e (-(m.left e:ℤ)) = start m e := by simp [node]

@[simp] theorem node_last (m : Layout K (Fin M)) (e : Fin M) :
    node m e ((m.right e:ℤ)+1) = start m e + (m.left e + 1 + m.right e) := by
  unfold node
  omega

theorem node_succ (m : Layout K (Fin M)) (e : Fin M) {i : ℤ} (hi : -(m.left e:ℤ) ≤ i) :
    node m e (i+1) = node m e i + 1 := by
  unfold node
  omega

theorem node_join (m : Layout K (Fin M)) {e f : Fin M} (hf : f.val = e.val+1) :
    node m e ((m.right e:ℤ)+1) = node m f (-(m.left f:ℤ)) := by
  rw [node_first,node_last]
  have hset : Finset.univ.filter (fun k : Fin M => k.val < f.val) =
      insert e (Finset.univ.filter (fun k : Fin M => k.val < e.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold start
  rw [hset, Finset.sum_insert (by simp),add_comm]

/-- Pull chronological weights back to both readings of every middle. -/
theorem of_chronological (m : Layout K (Fin M)) (v : ℕ → ℝ) (hv : ∀ s, 0 < v s)
    (hs : ∀ e i, -(m.left e:ℤ) ≤ i → i < (m.right e:ℤ) →
      v (node m e i+1) ≤ L * v (node m e i) ∧ v (node m e i) ≤ L * v (node m e i+1))
    (hg : ∀ e, v (node m e (m.right e)+1) ≤ G * v (node m e (m.right e)) ∧
      v (node m e (m.right e)) ≤ G * v (node m e (m.right e)+1)) :
    ItineraryWeight m (fun e i => v (node m e i)) L G := by
  refine ⟨fun e i _ => hv _,?_,?_,?_⟩
  · intro e i hi hi'
    rw [node_succ m e hi]
    exact hs e i hi hi'
  · intro e
    rw [node_succ m e (by omega : -(m.left e:ℤ) ≤ m.right e)]
    exact hg e
  · intro e f hf
    rw [node_join m hf]

end Kirchhoff.Weights.Inverse
