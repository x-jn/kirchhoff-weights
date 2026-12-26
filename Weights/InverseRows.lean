module

public import Weights.InverseFrames

@[expose] public section

/-!
# Join rows and line conditions

At an interior mark the right unstable and left stable rows implement
the internal jump. At the two global ends and the external ends of a
switch the same rows instead impose a scalar condition on one pair.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse
open scoped Classical

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)] {M : ℕ}

def prevEdge (e : Fin M) : Fin M := ⟨e.val-1,by omega⟩
def nextEdge (e : Fin M) : Fin M := ⟨min (e.val+1) (M-1),by omega⟩

theorem adjacent {e f : Fin M} (h : f.val = e.val+1) :
    nextEdge e = f ∧ prevEdge f = e := by
  constructor <;> apply Fin.ext <;> simp only [nextEdge,prevEdge] <;> omega

variable (m : Layout K (Fin M)) (I : ∀ k, S k) (w : Fin M → ℤ → ℝ)

def leftScale (e : Fin M) := w e (-(m.left e:ℤ))
def rightScale (e : Fin M) := w e ((m.right e:ℤ)+1)

def linkR (e : Fin M) (j : S (m.kind e)) := j = I (m.kind e) ∧ e.val + 1 < M
def linkL (e : Fin M) (j : S (m.kind e)) := j = I (m.kind e) ∧ 0 < e.val

def wiring : m.Wiring S := fun e j =>
  (if linkR m I e j then ⟨nextEdge e, I (m.kind (nextEdge e)),true⟩ else ⟨e,j,false⟩,
   if linkL m I e j then ⟨prevEdge e, I (m.kind (prevEdge e)),false⟩ else ⟨e,j,true⟩)

def coefficients (z : m.Ends S) : m.Ends S := fun e j =>
  (if linkR m I e j then leftScale m w (nextEdge e) / rightScale m w e else (z e j).1,
   if linkL m I e j then rightScale m w (prevEdge e) / leftScale m w e else (z e j).2)

def boundary (z : m.Ends S) : m.Ends S →L[ℝ] m.Ends S :=
  m.route S (wiring m I) (coefficients m I w z)

/-- The jump is in the right frame of edge e, in the convention
ξ⁻ − ξ⁺. To impose the manuscript's jump use its negative. -/
def corner (g : Fin M → Plane) (d : m.Ends S) : m.Ends S := fun e j =>
  (if linkR m I e j then (g e).1 / rightScale m w e else (d e j).1,
   if linkL m I e j then -(g (prevEdge e)).2 / leftScale m w e else (d e j).2)

def pack (r : m.States S) (d : m.Ends S) : m.States S :=
  fun e i => if i.val = -(m.left e:ℤ) then d e else r e i

theorem boundary_continuous : Continuous (boundary m I w) := by
  refine (m.route_continuous S (wiring m I)).comp ?_
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  have hz : Continuous (fun z : m.Ends S => z e j) :=
    (continuous_apply j).comp (continuous_apply e)
  unfold coefficients
  apply Continuous.prodMk
  · by_cases h : linkR m I e j
    · simp only [ite_eq_left h]
      exact continuous_const
    · simp only [ite_eq_right h]
      exact hz.fst
  · by_cases h : linkL m I e j
    · simp only [ite_eq_left h]
      exact continuous_const
    · simp only [ite_eq_right h]
      exact hz.snd

variable {W : Type*} [TopologicalSpace W]

omit [∀ k, Fintype (S k)] in
theorem corner_continuous {g : W → Fin M → Plane} {d : W → m.Ends S}
    (hg : Continuous g) (hd : Continuous d) :
    Continuous (fun t => corner m I w (g t) (d t)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  have h₁ : Continuous (fun t => d t e j) :=
    (continuous_apply j).comp ((continuous_apply e).comp hd)
  have h₂ (f : Fin M) : Continuous (fun t => g t f) := (continuous_apply f).comp hg
  unfold corner
  apply Continuous.prodMk
  · by_cases h : linkR m I e j
    · simp only [ite_eq_left h]
      exact (h₂ e).fst.div_const _
    · simp only [ite_eq_right h]
      exact h₁.fst
  · by_cases h : linkL m I e j
    · simp only [ite_eq_left h]
      exact (h₂ (prevEdge e)).snd.neg.div_const _
    · simp only [ite_eq_right h]
      exact h₁.snd

omit [∀ k, Fintype (S k)] in
theorem pack_continuous {r : W → m.States S} {d : W → m.Ends S}
    (hr : Continuous r) (hd : Continuous d) :
    Continuous (fun t => pack m (r t) (d t)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  unfold pack
  by_cases h : i.val = -(m.left e:ℤ)
  · simp only [ite_eq_left h]
    exact (continuous_apply e).comp hd
  · simp only [ite_eq_right h]
    exact (continuous_apply i).comp ((continuous_apply e).comp hr)


variable {m I w} {G L' T : ℝ} {z : m.Ends S} {g : Fin M → Plane} {d : m.Ends S}

theorem boundary_bound (I : ∀ k, S k) (hw : ItineraryWeight m w L' G) (hG : 1 ≤ G)
    (hz : ∀ e j, ‖z e j‖ ≤ 1) :
    ‖boundary m I (kept m w) z‖ ≤ G := by
  apply (m.route_bound S _ _).trans
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hG)).2
  intro e
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hG)).2
  intro j
  have he := (hz e j).trans hG
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at he
  unfold coefficients
  rw [Prod.norm_def, Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor
  · by_cases h : linkR m I e j
    · rw [ite_eq_left h]
      exact (hw.join (e := e) (f := nextEdge e)
        (by have := h.2; simp only [nextEdge]; omega)).1
    · rw [ite_eq_right h]
      exact he.1
  · by_cases h : linkL m I e j
    · rw [ite_eq_left h]
      exact (hw.join (e := prevEdge e) (f := e)
        (by have := h.2; simp only [prevEdge]; omega)).2
    · rw [ite_eq_right h]
      exact he.2

omit [∀ k, Fintype (S k)] in
theorem corner_bound (I : ∀ k, S k)
    (hg : ∀ e f : Fin M, f.val = e.val+1 →
      |(g e).1 / rightScale m w e| ≤ T ∧ |-(g e).2 / leftScale m w f| ≤ T)
    (hd : ∀ e j, ‖d e j‖ ≤ T) :
    ∀ e j, ‖corner m I w g d e j‖ ≤ T := by
  intro e j
  have he := hd e j
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at he
  unfold corner
  rw [Prod.norm_def, Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor
  · by_cases h : linkR m I e j
    · rw [ite_eq_left h]
      exact (hg e (nextEdge e) (by have := h.2; simp only [nextEdge]; omega)).1
    · rw [ite_eq_right h]
      exact he.1
  · by_cases h : linkL m I e j
    · rw [ite_eq_left h]
      exact (hg (prevEdge e) e (by have := h.2; simp only [prevEdge]; omega)).2
    · rw [ite_eq_right h]
      exact he.2

theorem pack_bound (hT : 0 ≤ T) {r : m.States S}
    (hr : ∀ (e : Fin M) (i : Times m e), i.val ≠ -(m.left e:ℤ) → ‖r e i‖ ≤ T)
    (hd : ∀ e j, ‖d e j‖ ≤ T) : ‖pack m r d‖ ≤ T := by
  apply (pi_norm_le_iff_of_nonneg hT).2
  intro e
  apply (pi_norm_le_iff_of_nonneg hT).2
  intro i
  unfold pack
  split
  · exact (pi_norm_le_iff_of_nonneg hT).2 (hd e)
  · exact hr e i ‹_›

/-- The first row at every edge contains both endpoint equations. -/
def Rows (m : Layout K (Fin M)) (I : ∀ k, S k) (w : Fin M → ℤ → ℝ)
    (z : m.Ends S) (g : Fin M → Plane) (d : m.Ends S) (x : m.States S) : Prop :=
  m.incoming S x - boundary m I w z (m.outgoing S x) = corner m I w g d

theorem network_iff {A : ∀ k, ℤ → Operator (S k)} {x r : m.States S} :
    network m A w (boundary m I w z) x = pack m r (corner m I w g d) ↔
    Rows m I w z g d x ∧
    ∀ e (i j : Times m e), j.val = i.val+1 →
      x e j - scaled (A (m.kind e)) (w e) i.val (x e i) = r e j := by
  constructor
  · intro h
    constructor
    · unfold Rows
      funext e
      rw [← network_first _ A,h]
      simp [pack,first]
    · intro e i j hij
      obtain ⟨i,hi,hi'⟩ := i
      obtain ⟨j,hj,hj'⟩ := j
      change j = i+1 at hij
      subst j
      have hstep := network_step m A w (boundary m I w z) x e i hi (by omega)
      rw [h,pack,ite_eq_right (by change i+1 ≠ -(m.left e:ℤ); omega)] at hstep
      exact hstep.symm
  · rintro ⟨h₁,h₂⟩
    funext e i
    by_cases hi : i.val = -(m.left e:ℤ)
    · rw [show i = first _ _ from Subtype.ext hi,network_first]
      unfold Rows at h₁
      rw [h₁]
      simp [pack,first]
    · obtain ⟨k,hk,hk'⟩ := i
      change k ≠ -(m.left e:ℤ) at hi
      let b := k-1
      have he : k = b+1 := by unfold b; omega
      have hlt : -(m.left e:ℤ) ≤ b := by omega
      have hrt : b < (m.right e:ℤ)+1 := by omega
      have hstep := network_step m A w (boundary m I w z) x e b hlt hrt
      have hr := h₂ e ⟨b,hlt,hrt.le⟩ ⟨k,hk,hk'⟩ he
      rw [pack,ite_eq_right hi]
      rw [← hr]
      simpa only [← he,scaled_apply] using hstep


section Reading

variable (m I w z g d) (x : m.States S)

def RowR (e : Fin M) (j : S (m.kind e)) :=
  ((m.incoming S x - boundary m I w z (m.outgoing S x)) e j).1 =
    (corner m I w g d e j).1

def RowL (e : Fin M) (j : S (m.kind e)) :=
  ((m.incoming S x - boundary m I w z (m.outgoing S x)) e j).2 =
    (corner m I w g d e j).2

theorem rows_iff : Rows m I w z g d x ↔
    ∀ e j, RowR m I w z g d x e j ∧ RowL m I w z g d x e j := by
  unfold Rows RowR RowL
  constructor
  · intro h e j
    rw [h]
    exact ⟨rfl,rfl⟩
  · intro h
    funext e j
    exact Prod.ext (h e j).1 (h e j).2

theorem rowR_line {e : Fin M} {j : S (m.kind e)} (h : ¬linkR m I e j) :
    RowR m I w z g d x e j ↔
      (x e (last _ _) j).1 - (z e j).1 * (x e (last _ _) j).2 = (d e j).1 := by
  rw [RowR,Pi.sub_apply,Pi.sub_apply,Prod.fst_sub,boundary,Layout.route_apply]
  simp only [wiring,coefficients,corner,ite_eq_right h]
  rfl

theorem rowL_line {e : Fin M} {j : S (m.kind e)} (h : ¬linkL m I e j) :
    RowL m I w z g d x e j ↔
      (x e (first _ _) j).2 - (z e j).2 * (x e (first _ _) j).1 = (d e j).2 := by
  rw [RowL,Pi.sub_apply,Pi.sub_apply,Prod.snd_sub,boundary,Layout.route_apply]
  simp only [wiring,coefficients,corner,ite_eq_right h]
  rfl

theorem rowR_join {e f : Fin M} (hf : f.val = e.val+1) :
    RowR m I w z g d x e (I (m.kind e)) ↔
      (x e (last _ _) (I (m.kind e))).1 - leftScale m w f / rightScale m w e *
        (x f (first _ _) (I (m.kind f))).1 = (g e).1 / rightScale m w e := by
  have h : linkR m I e (I (m.kind e)) := ⟨rfl,by omega⟩
  rw [RowR,Pi.sub_apply,Pi.sub_apply,Prod.fst_sub,boundary,Layout.route_apply]
  simp only [wiring,coefficients,corner,ite_eq_left h]
  have hn := (adjacent hf).1
  subst f
  rfl

theorem rowL_join {e f : Fin M} (hf : f.val = e.val+1) :
    RowL m I w z g d x f (I (m.kind f)) ↔
      (x f (first _ _) (I (m.kind f))).2 - rightScale m w e / leftScale m w f *
        (x e (last _ _) (I (m.kind e))).2 = -(g e).2 / leftScale m w f := by
  have h : linkL m I f (I (m.kind f)) := ⟨rfl,by omega⟩
  rw [RowL,Pi.sub_apply,Pi.sub_apply,Prod.snd_sub,boundary,Layout.route_apply]
  simp only [wiring,coefficients,corner,ite_eq_left h]
  have hn := (adjacent hf).2
  subst e
  rfl

theorem rows_join (hw : ∀ e i, 0 < w e i) {e f : Fin M} (hf : f.val = e.val+1) :
    RowR m I w z g d x e (I (m.kind e)) ∧ RowL m I w z g d x f (I (m.kind f)) ↔
      rightScale m w e • x e (last _ _) (I (m.kind e)) -
      leftScale m w f • x f (first _ _) (I (m.kind f)) = g e := by
  rw [rowR_join _ _ _ _ _ _ _ hf,rowL_join _ _ _ _ _ _ _ hf]
  exact (join_rows (hw _ _) (hw _ _) _ _ _).symm

end Reading

end Kirchhoff.Weights.Inverse
