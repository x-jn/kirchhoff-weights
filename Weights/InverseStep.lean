module

public import Weights.InverseSystem

@[expose] public section

/-!
# The active update on a sequence of sections

Stopped maps are evaluated at the source. Their residual is stored in
the receiving row, including the step just before a change of clock.
Model values may differ at internal joins. The prescribed jumps remove
exactly these differences. Endpoint centers are the variable marked
coordinates internally and zero externally.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse
open scoped Classical

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)] {M : ℕ}
    (m : Layout K (Fin M)) (I : ∀ k, S k) (A : ∀ k, ℤ → Operator (S k))

/-- The value at the first node is irrelevant to every step row. -/
def earlier (e : Fin M) (i : Times m e) : Times m e :=
  ⟨max (-(m.left e:ℤ)) (i.val-1),by
    have hi := i.property.2
    constructor <;> omega⟩

theorem earlier_eq {e : Fin M} {i j : Times m e} (hij : j.val = i.val+1) :
    earlier m e j = i := by
  apply Subtype.ext
  have hi := i.property.1
  simp only [earlier,hij]
  omega

theorem earlier_step {e : Fin M} {j : Times m e} (hj : j.val ≠ -(m.left e:ℤ)) :
    j.val = (earlier m e j).val+1 := by
  have h := j.property.1
  simp only [earlier]
  omega

def source (Y₀ Y G : m.States S) : m.States S := fun e j =>
  let i := earlier m e j
  G e i - Y₀ e j - A (m.kind e) i.val (Y e i - Y₀ e i)

def modelJump (Y₀ : m.States S) : Fin M → Plane := fun e =>
  Y₀ (nextEdge e) (first _ _) (I (m.kind (nextEdge e))) -
    Y₀ e (last _ _) (I (m.kind e))

def lineData (p : Forms m S) (Y₀ B : m.States S) : m.Ends S := fun e j =>
  (if linkR m I e j then 0 else
     (p e j).1 (B e (last _ _) j - Y₀ e (last _ _) j),
   if linkL m I e j then 0 else
     (p e j).2 (B e (first _ _) j - Y₀ e (first _ _) j))

def Joined (Y : m.States S) : Prop :=
  ∀ e f : Fin M, f.val = e.val+1 →
    Y e (last _ _) (I (m.kind e)) = Y f (first _ _) (I (m.kind f))

def Boundary (p : Forms m S) (B Z : m.States S) : Prop :=
  (∀ e j, ¬linkR m I e j → (p e j).1 (Z e (last _ _) j - B e (last _ _) j) = 0) ∧
  (∀ e j, ¬linkL m I e j → (p e j).2 (Z e (first _ _) j - B e (first _ _) j) = 0)

/-- The formula satisfied by the output Z when the input is Y. -/
def Update (Y G Z : m.States S) : Prop :=
  ∀ e (i j : Times m e), j.val = i.val+1 →
    Z e j = G e i + A (m.kind e) i.val (Z e i - Y e i)

def Orbit (G Y : m.States S) : Prop :=
  ∀ e (i j : Times m e), j.val = i.val+1 → Y e j = G e i

theorem source_eq (Y₀ Y G : m.States S) {e : Fin M} {i j : Times m e}
    (hij : j.val = i.val+1) :
    source m A Y₀ Y G e j =
      G e i - Y₀ e j - A (m.kind e) i.val (Y e i - Y₀ e i) := by
  simp only [source,earlier_eq m hij]

omit [∀ k, Fintype (S k)] in
theorem modelJump_eq (Y₀ : m.States S) {e f : Fin M} (hf : f.val = e.val+1) :
    modelJump m I Y₀ e =
      Y₀ f (first _ _) (I (m.kind f)) - Y₀ e (last _ _) (I (m.kind e)) := by
  rw [modelJump,(adjacent hf).1]

theorem update_iff (Y₀ Y G Z : m.States S) :
    Recurrence m A (source m A Y₀ Y G) (Z-Y₀) ↔ Update m A Y G Z := by
  unfold Recurrence Update
  apply forall_congr'
  intro e
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hij
  simp only [Pi.sub_apply,source_eq m A Y₀ Y G hij,map_sub]
  rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  abel_nf

theorem update_fixed (Y G : m.States S) :
    Update m A Y G Y ↔ Orbit m G Y := by
  simp only [Update,Orbit,sub_self,map_zero,add_zero]

omit [∀ k, Fintype (S k)] in
theorem endConditions_iff (p : Forms m S) (Y₀ B Z : m.States S) :
    EndConditions m I p (modelJump m I Y₀) (lineData m I p Y₀ B) (Z-Y₀) ↔
      Joined m I Z ∧ Boundary m I p B Z := by
  have he (x y a b : Plane) : x-a-(y-b) = b-a ↔ x = y := by
    rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add]
    abel_nf
  have hp (P : Plane →L[ℝ] ℝ) (x y a : Plane) :
      P (x-a) = P (y-a) ↔ P (x-y) = 0 := by
    simp only [map_sub, sub_left_inj, sub_eq_zero]
  constructor
  · rintro ⟨hj,hr,hl⟩
    refine ⟨fun e f hf => ?_,fun e j h => ?_,fun e j h => ?_⟩
    · have h := hj e f hf
      rw [modelJump_eq m I _ hf] at h
      exact (he _ _ _ _).mp h
    · apply (hp _ _ _ (Y₀ e (last _ _) j)).mp
      simpa only [Pi.sub_apply,lineData,ite_eq_right h] using hr e j h
    · apply (hp _ _ _ (Y₀ e (first _ _) j)).mp
      simpa only [Pi.sub_apply,lineData,ite_eq_right h] using hl e j h
  · rintro ⟨hj,hr,hl⟩
    refine ⟨fun e f hf => ?_,fun e j h => ?_,fun e j h => ?_⟩
    · rw [modelJump_eq m I _ hf]
      exact (he _ _ _ _).mpr (hj e f hf)
    · simp only [lineData,ite_eq_right h,Pi.sub_apply]
      exact (hp _ _ _ _).mpr (hr e j h)
    · simp only [lineData,ite_eq_right h,Pi.sub_apply]
      exact (hp _ _ _ _).mpr (hl e j h)

theorem equations_update (p : Forms m S) (Y₀ Y G B Z : m.States S) :
    Equations m I A p (modelJump m I Y₀) (lineData m I p Y₀ B)
      (source m A Y₀ Y G) (Z-Y₀) ↔
      Update m A Y G Z ∧ Joined m I Z ∧ Boundary m I p B Z := by
  rw [Equations,update_iff,endConditions_iff]

variable {W : Type*} [TopologicalSpace W] {m}

theorem source_continuous {Y G : W → m.States S} (Y₀ : m.States S)
    (hy : Continuous Y) (hg : Continuous G) :
    Continuous (fun t => source m A Y₀ (Y t) (G t)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  have h (V : W → m.States S) (hv : Continuous V) :
      Continuous (fun t => V t e (earlier m e i)) :=
    (continuous_apply _).comp ((continuous_apply e).comp hv)
  exact ((h G hg).sub continuous_const).sub
    ((A _ _).continuous.comp ((h Y hy).sub continuous_const))

omit [∀ k, Fintype (S k)] in
theorem lineData_continuous {p : W → Forms m S} {B : W → m.States S}
    (Y₀ : m.States S) (hp : Continuous p) (hb : Continuous B) :
    Continuous (fun t => lineData m I (p t) Y₀ (B t)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  have h : Continuous (fun t => p t e j) :=
    (continuous_apply j).comp ((continuous_apply e).comp hp)
  have hB (i : Times m e) : Continuous (fun t => B t e i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply e).comp hb))
  unfold lineData
  apply Continuous.prodMk
  · by_cases hr : linkR m I e j
    · simp only [ite_eq_left hr]
      exact continuous_const
    · simp only [ite_eq_right hr]
      exact h.fst.clm_apply ((hB _).sub continuous_const)
  · by_cases hl : linkL m I e j
    · simp only [ite_eq_left hl]
      exact continuous_const
    · simp only [ite_eq_right hl]
      exact h.snd.clm_apply ((hB _).sub continuous_const)

end Kirchhoff.Weights.Inverse
