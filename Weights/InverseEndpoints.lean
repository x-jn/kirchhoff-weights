module

public import Weights.InverseOnLines

@[expose] public section

/-!
# Changing endpoint references and changing prepared lines

A single Euclidean estimate covers a change of the marked center,
a new switch with a small omitted pair, and an old switch whose
prepared vector changes. It contains no distance between unoriented
unit normals and only uses the oriented normalization at the inner end.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse
open Cascade.Directions (Op asPair asPair_symm_bound perp line axis norm_perp
  mem_line_iff perp_axis pull_ne_zero)
open Cascade.MarkedFrames (along Block)
open Cascade.Trial.Active (Periods)
open scoped RealInnerProductSpace InnerProduct Classical

/-- Choose the old endpoint y on the old line. The term involving the
angle is zero when the endpoint condition has a fixed line. -/
def EndComparison (T : Op) (v : Euclidean) (a : Plane) (r : ℝ) : Prop :=
  ∃ U : Op, U.det = 1 ∧ ∃ y ∈ line U v,
    ‖asPair.symm a - y‖ + ‖y‖ * ‖axis U v - axis T v‖ ≤ r

variable {T U : Op} {v : Euclidean} {a x b b₀ : Plane} {r : ℝ}

theorem EndComparison.fresh (hd : T.det = 1) (ha : ‖asPair.symm a‖ ≤ r) :
    EndComparison T v a r := by
  exact ⟨T,hd,0,(line T v).zero_mem,by simpa using ha⟩

theorem EndComparison.moving_center (hd : T.det = 1)
    (hx : asPair.symm (x-b₀) ∈ line T v) (hb : ‖asPair.symm (b-b₀)‖ ≤ r) :
    EndComparison T v (b-x) r := by
  have h : asPair.symm (b₀-x) ∈ line T v := by
    rw [← neg_sub, map_neg]
    exact (line T v).neg_mem hx
  refine ⟨T,hd,_,h,?_⟩
  simpa only [← map_sub,sub_sub_sub_cancel_right,sub_self,norm_zero,mul_zero,add_zero] using hb

theorem EndComparison.old (hd : U.det = 1) (hx : asPair.symm x ∈ line U v)
    (hc : ‖asPair.symm x‖ * ‖axis U v - axis T v‖ ≤ r) :
    EndComparison T v (0-x) r := by
  refine ⟨U,hd,-asPair.symm x,(line U v).neg_mem hx,?_⟩
  simpa only [zero_sub,map_neg,sub_self,norm_zero,zero_add,norm_neg] using hc

theorem EndComparison.bound (h : EndComparison T v a r)
    (hd : T.det = 1) (hv : ‖v‖ = 1) : |endRow T v a| ≤ r := by
  obtain ⟨U,hu,y,hy,he⟩ := h
  let z := ⟪v,y⟫ • axis T v
  have hz : perp T v z = 0 := by simp [z,perp_axis]
  have hyz : ‖y-z‖ ≤ ‖y‖ * ‖axis U v - axis T v‖ := by
    have heq : y-z = ⟪v,y⟫ • (axis U v - axis T v) := by
      rw [smul_sub,← (mem_line_iff (pull_ne_zero hu hv)).mp hy]
    rw [heq,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [hv,one_mul] using abs_real_inner_le_norm v y) (norm_nonneg _)
  have hp := (perp T v).le_opNorm (asPair.symm a-z)
  rw [map_sub,hz,sub_zero,norm_perp (pull_ne_zero hd hv),one_mul,Real.norm_eq_abs] at hp
  exact hp.trans ((norm_sub_le_norm_sub_add_norm_sub _ y _).trans
    ((add_le_add le_rfl hyz).trans he))

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)] {M : ℕ}
    (m : Layout K (Fin M)) (I : ∀ k, S k) (P Q : Periods S)
    (α : ℝ) (w : Fin M → ℤ → ℝ)

/-- Only the projections present in the physical system have to be
checked. Internal forms at joins are deleted before taking the bound. -/
def EndComparisons (T : Bands m S) (Y₀ B : m.States S) (N : ℝ) : Prop :=
  (∀ e j, ¬linkR m I e j →
    EndComparison (T e j).1 (along (Q (m.kind e) j) .future)
      (center m I B e (last _ _) j - Y₀ e (last _ _) j)
      (width m I α w e ((m.right e:ℤ)+1) j * N)) ∧
  (∀ e j, ¬linkL m I e j →
    EndComparison (T e j).2 (along (P (m.kind e) j) .past)
      (center m I B e (first _ _) j - Y₀ e (first _ _) j)
      (width m I α w e (-(m.left e:ℤ)) j * N))

variable {m I P Q α w} {Y₀ B : m.States S} {L H N κ : ℝ}

omit [∀ k, Fintype (S k)] in
theorem EndComparisons.bound {T : Bands m S}
    (h : EndComparisons m I P Q α w T Y₀ B N)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hw : ItineraryWeight m w L H) (hc : BandsClose m P Q T κ) (hN : 0 ≤ N) :
    EndBound m I α w (lineData m I (endForms m P Q T) Y₀ (center m I B)) N := by
  intro e j
  have hz (i : Times m e) : 0 ≤ width m I α w e i.val j * N :=
    mul_nonneg (mul_nonneg (hw.pos e i.val i.property).le
      (Profile.weight_pos _ _ _ _).le) hN
  constructor
  · by_cases hj : linkR m I e j
    · simp only [lineData,ite_eq_left hj,abs_zero]
      exact hz (last _ _)
    · simp only [lineData,ite_eq_right hj]
      exact (h.1 e j hj).bound (hc e j).1 ((hr _ _).endpoint .future).1
  · by_cases hj : linkL m I e j
    · simp only [lineData,ite_eq_left hj,abs_zero]
      exact hz (first _ _)
    · simp only [lineData,ite_eq_right hj]
      exact (h.2 e j hj).bound (hc e j).2.1 ((hl _ _).endpoint .past).1

omit [∀ k, Fintype (S k)] in
theorem last_jump (hw : ItineraryWeight m w L H) (hN : 0 ≤ N)
    (hjoined : ∀ e f : Fin M, f.val = e.val+1 → f.val+1 < M →
      Y₀ e (last _ _) (I (m.kind e)) = Y₀ f (first _ _) (I (m.kind f)))
    (hnew : ∀ e f : Fin M, f.val = e.val+1 → f.val+1 = M →
      ‖Y₀ e (last _ _) (I (m.kind e)) - Y₀ f (first _ _) (I (m.kind f))‖ ≤
        w e ((m.right e:ℤ)+1) * N) :
    JumpBound m w (modelJump m I Y₀) N := by
  intro e f hf
  rw [modelJump_eq m I _ hf,norm_sub_rev]
  by_cases hn : f.val+1 = M
  · exact hnew e f hf hn
  rw [hjoined e f hf (by omega),sub_self,norm_zero]
  exact mul_nonneg (hw.pos e _ (last _ _).property).le hN

end Kirchhoff.Weights.Inverse
