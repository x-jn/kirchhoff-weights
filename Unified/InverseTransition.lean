module

public import Unified.InverseOld
public import Unified.BootstrapJump
public import Unified.BootstrapShot

@[expose] public section

/-!
# All endpoint comparisons for one extension

For a shared endpoint strictly before the append time we use the old
line. At the append time and beyond it the radius itself is sufficient.
At the first internal endpoint the center is the original truncated
reference, so there is no residual from the old solution.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Weights.Inverse Module Cascade.UniformInverse
open Cascade.Directions (Op asPair asPair_symm_bound line axis)
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (along Block)
open Cascade.Wiring (external_other)
open Bootstrap (Reference Parameters evaluate Regular ExternalSize)
open Kirchhoff.Unified.Stage.Passive (Slot)

variable {ι : Type} {S : ι → Type} {M : ℕ}
    {m : Layout ι (Fin (M+1))} {I : ∀ k, S k}
    {P Q : Periods S} {T : Bands m S} {X Y Z : m.States S}
    {E : Type} [PseudoMetricSpace E] {F : Reference m S E}
    {q q' : Parameters m E} {V : Set E}
    {a R α μ L J C B η κ : ℝ} {w : Fin (M+1) → ℤ → ℝ}

def Aligned (m : Layout ι (Fin (M+1))) (I : ∀ k, S k) (P Q : Periods S)
    (Z Y : m.States S) : Prop :=
  (∀ e : Fin (M+1), e.val = 0 → asPair.symm ((Y-Z) e (first _ _) (I _)) ∈
    ℝ ∙ along (P (m.kind e) (I _)) .past) ∧
  (∀ e : Fin (M+1), e.val = M → asPair.symm ((Y-Z) e (last _ _) (I _)) ∈
    ℝ ∙ along (Q (m.kind e) (I _)) .future)

def RetainedLines (m : Layout ι (Fin (M+1))) (I : ∀ k, S k)
    (P Q : Periods S) (T : Bands m S) (Y : m.States S)
    (r w : ℕ → ℝ) : Prop :=
  ∀ i : Slot m I, i.markIndex < M →
    ∃ A : Op, A.det = 1 ∧ asPair.symm (i.active Y) ∈ line A (i.vector P Q) ∧
      r i.inner * ‖axis A (i.vector P Q) - axis (i.product T) (i.vector P Q)‖ ≤ w i.inner

theorem move_aligned (h : Aligned m I P Q Z Y) (hxy : NodeBound m I α w (X-Z) (L*J))
    (hw : ∀ e (i : Times m e), 0 ≤ w e i.val) (hB : 2*(L*J) ≤ B) :
    (∀ e : Fin (M+1), e.val = 0 → let j := I (m.kind e)
      ShiftedEnd (along (P (m.kind e) j) .past) (X e (first _ _) j) (Y e (first _ _) j)
        (w e (-(m.left e:ℤ)) * B)) ∧
    (∀ e : Fin (M+1), M+1 ≤ e.val+1 → let j := I (m.kind e)
      ShiftedEnd (along (Q (m.kind e) j) .future) (X e (last _ _) j) (Y e (last _ _) j)
        (w e ((m.right e:ℤ)+1) * B)) := by
  have he (e : Fin (M+1)) (i : Times m e) :
      ‖asPair.symm (X e i (I _) - Z e i (I _))‖ ≤ w e i.val * B := by
    have hu := hxy e i (I _)
    simp only [width,Profile.weight,Profile.exponent,Cascade.Wiring.external_internal,
      Bool.false_eq_true,ite_false,neg_zero,zero_mul,Real.exp_zero,mul_one] at hu

    refine (asPair_symm_bound _).trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hB (hw e i)
  exact ⟨fun e h₀ => ⟨_,h.1 e h₀,he e (first _ _)⟩,
    fun e h₁ => ⟨_,h.2 e (by omega),he e (last _ _)⟩⟩

variable {S₀ H₀ U : ℕ → ℝ} {p : ℕ → ℕ} {K W : ℕ}
    {kind : Fin (M+1) → ι}

theorem transition_ends
    {F : Reference (layout kind S₀ H₀ p) S E}
    {q q' : Parameters (layout kind S₀ H₀ p) E}
    {Y : (layout kind S₀ H₀ p).States S} {T : Bands (layout kind S₀ H₀ p) S}
    (h : Schedule a R U S₀ H₀) (hallow : Allowed S₀ H₀ W p)
    (hμ : α < μ) (htr : Truncation a R α μ η U S₀)
    (hr : Regular F I α L V) (he : ExternalSize F I μ L V)
    (hq : ∀ e i, q e i ∈ V) (hq' : ∀ e i, q' e i ∈ V)
    (hshift : ∀ e i, dist (q' e i) (q e i) ≤
      weight a R α U S₀ H₀ p K M (node (layout kind S₀ H₀ p) e i.val) * J)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hB₁ : 2*(L*J) ≤ B) (hB₂ : 2*C+2*L*η ≤ B)

    (hl : ∀ k j, Block (P k j)) (hu : ∀ k j, Block (Q k j))
    (hc : BandsClose (layout kind S₀ H₀ p) P Q T κ)
    (hf : FixedEnds (layout kind S₀ H₀ p) I T)
    (hm : NodeBound (layout kind S₀ H₀ p) I α
      (fun e i => radius a R U S₀ H₀ p (node (layout kind S₀ H₀ p) e i)) (Y-evaluate F q) C)
    (hmodel : Aligned (layout kind S₀ H₀ p) I P Q (evaluate F q) Y)
    (hold : RetainedLines (layout kind S₀ H₀ p) I P Q T Y
      (radius a R U S₀ H₀ p) (weight a R α U S₀ H₀ p K M)) :
    EndComparisons (layout kind S₀ H₀ p) I P Q α
      (fun e i => weight a R α U S₀ H₀ p K M (node (layout kind S₀ H₀ p) e i))
      T Y (evaluate F q') B := by
  let W' e i := weight a R α U S₀ H₀ p K M (node (layout kind S₀ H₀ p) e i)
  have hw (e) (i : Times (layout kind S₀ H₀ p) e) : 0 ≤ W' e i.val :=
    (h.weight_pos ..).le
  obtain ⟨h₁,h₂⟩ := move_aligned (w := W') hmodel
    (hr.shift hL hq hq' hshift) hw hB₁
  refine boundary_comparisons hB hc hf hl hu h₁ h₂ ?_
  intro i
  have hx : ‖asPair.symm (i.active (evaluate F q))‖ ≤ 2*L*i.scale μ := by
    rw [mul_assoc]
    exact (asPair_symm_bound _).trans (mul_le_mul_of_nonneg_left
      (he i.edge i.time i.pair i.external _ (hq i.edge i.time)) (by norm_num))

  have hy : ‖i.active (Y-evaluate F q)‖ ≤
      radius a R U S₀ H₀ p i.inner * i.scale α * C := by
    have h' := hm i.edge i.time i.pair
    rw [width,Profile.weight,Profile.exponent,external_other _ i.external] at h'
    exact h'
  refine ⟨_,i.old_size h hallow hμ htr (by positivity : 0 ≤ 2*L) hB₂ hx hy,?_⟩
  rcases lt_or_ge i.markIndex M with hi|hi
  · exact Or.inr (hold i hi)
  · left
    change radius a R U S₀ H₀ p i.inner ≤ weight a R α U S₀ H₀ p K M i.inner
    apply Damping.Extension.radius_le_weight _ (delta_pos ..).le
    rw [i.inner_eq]
    exact Damping.Waits.middle_mono _ _ _ hi

end Kirchhoff.Unified.Stage
