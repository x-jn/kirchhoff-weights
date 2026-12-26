module

public import Damping.TransferLow
public import Damping.ArcsInitial
public import Damping.ArcsActive

@[expose] public section

/-!
# Initial alignment at fixed active parameters

Both low positions vanish. The velocity of the low label is controlled
by the non-low chart, because the active energies agree exactly after
reading the parameter of the actual state. This also applies when the
two-mode ideal orbit is embedded in a three-mode return.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Arcs Finset Real

variable {ι : Type*} [DecidableEq ι] {I A P : Finset ι}
variable {x v y w : ι → ℝ → ℝ} {i : ι} {C T β b δ J r : ℝ} {ρ d W η : ι → ℝ}

theorem chart_gap (hA : A.card ≤ 3) (hδ : 0 ≤ δ)
    (h : ∀ j ∈ A.erase i, deviation x v y w j ≤ δ) :
    activeGap (A.erase i) x v y w 0 0 ≤ 6 * δ := by
  rw [show (6:ℝ) = 3 * 2 by norm_num, mul_assoc]
  refine sum_three ((card_le_card (erase_subset i A)).trans hA) (by positivity) ?_
  intro j hj
  rw [two_mul]
  exact add_le_add ((le_amp_fst _ _).trans (h j hj)) ((le_amp_snd _ _).trans (h j hj))

omit [DecidableEq ι] in
theorem deviation_le_gap (x v y w : ι → ℝ → ℝ) (hi : i ∈ A) :
    deviation x v y w i ≤ activeGap A x v y w 0 0 := by
  have h₁ := le_add_of_nonneg_right (abs_nonneg (v i 0 - w i 0))
    (a := |x i 0 - y i 0|)
  have h₂ := le_add_of_nonneg_left (abs_nonneg (x i 0 - y i 0))
    (a := |v i 0 - w i 0|)
  refine (amp_le h₁ h₂).trans ?_
  exact single_le_sum (f := fun j => |x j 0-y j 0| + |v j 0-w j 0|)
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hi

def rootPrice (C : ℝ) := gapPrice C (Arcs.ceiling C) 6 0


theorem read_initial (h : Bounded I β C T r W ρ d x v)
    (hg : Bounded A b C T 0 0 η 0 y w) (ha : I = P ∪ A) (hd : Disjoint P A)
    (hQ : (b, energy A b y w 0) = parameter I P β x v 0)
    (hA : A.card ≤ 3) (hi : i ∈ A) (hx : x i 0 = 0) (hy : y i 0 = 0)
    (hs : 1 ≤ C * |v i 0 + w i 0|) (hδ : 0 ≤ δ) (hJ : rootPrice C ≤ J)
    (hxy : ∀ j ∈ A.erase i, deviation x v y w j ≤ δ) :
    ∀ j ∈ A, deviation x v y w j ≤ J * δ := by
  subst I
  have h₀ := Set.left_mem_Icc.mpr h.time
  have hq : b = stiffness P β x 0 := congrArg Prod.fst hQ
  have he : energy A b y w 0 = activeEnergy (P ∪ A) P β x v 0 := congrArg Prod.snd hQ
  rw [activeEnergy_eq hd, ← hq] at he
  have hb : stiffness A b x 0 ≤ Arcs.ceiling C := by
    rw [hq, stiffness, stiffness, add_assoc, ← mass_union hd]
    exact h.control.upper _ h₀
  have hh := low_recovery hi hx hy hs h.toWindow.pos.le
    (fun _ hj => ⟨(le_amp_fst _ _).trans (h.amp_le (subset_union_right hj) h₀),
      (le_amp_snd _ _).trans (h.amp_le (subset_union_right hj) h₀)⟩)
    (fun _ hj => ⟨(le_amp_fst _ _).trans (hg.amp_le hj h₀),
      (le_amp_snd _ _).trans (hg.amp_le hj h₀)⟩)
    hg.beta.le hg.beta.le hb (hg.control.upper _ h₀)
    (by simp : |b-b| ≤ 0*δ) (by rw [he,sub_self,abs_zero,zero_mul])
    (chart_gap hA hδ hxy)
  intro j hj
  refine (deviation_le_gap x v y w hj).trans (hh.trans ?_)
  have he' : gapPrice C (Arcs.ceiling C) (6*δ) (0*δ) = rootPrice C * δ := by
    unfold rootPrice gapPrice
    ring
  exact he'.trans_le (mul_le_mul_of_nonneg_right hJ hδ)

end Damping.Transfer
