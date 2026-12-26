module

public import Weights.FactorsCut

@[expose] public section

/-!
# The passive frequency factor on bounded intervals

The passive transfer is the identity at zero frequency. For two
choices of parameters and initial states, subtract their frequency
derivatives and use the mean value theorem along the frequency axis.
This retains a factor of the frequency at every return, including the
middle flight, even as the frequency approaches zero.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Set Metric Modal Modal.Mark Cascade ParameterBounds
open scoped ContDiff

/-- The parameter set need not be convex. Only the frequency segment
between zero and the given frequency enters the mean value estimate. -/
theorem frequency_gain {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set X} {L : ℝ} (hS : IsCompact S) (F : X → ℝ → Y)
    (hs : ∀ z ∈ S ×ˢ Icc 0 L, ContDiffAt ℝ ∞ (Function.uncurry F) z)
    (h₀ : ∀ x ∈ S, ∀ y ∈ S, F x 0 = F y 0) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ S, ∀ y ∈ S, ∀ ρ ∈ Icc 0 L,
      ‖F x ρ - F y ρ‖ ≤ C * ρ * ‖x-y‖ := by
  obtain ⟨R,B,_,_,hb⟩ := compact_bound (hS.prod isCompact_Icc)
    (f := Function.uncurry (D F)) (fun z hz => smooth_D (hs z hz))
  filter_upwards [eventually_ge_atTop B] with C hC x hx y hy ρ hρ
  have hd (u) (hu : u ∈ S) (t) (ht : t ∈ Icc 0 L) : DifferentiableAt ℝ (F u) t :=
    ((hs (u,t) ⟨hu,ht⟩).differentiableAt (by simp)).comp t
      (hasFDerivAt_prodMk_right u t).differentiableAt
  let G := fun t => F x t - F y t
  have hg (t) (ht : t ∈ Icc 0 L) : DifferentiableAt ℝ G t :=
    (hd x hx t ht).sub (hd y hy t ht)
  have hdg (t) (ht : t ∈ Icc 0 L) : ‖fderiv ℝ G t‖ ≤ B * ‖x-y‖ := by
    have h := hb.change (x,t) (self_subset_cthickening _ ⟨hx,ht⟩)
      (y,t) (self_subset_cthickening _ ⟨hy,ht⟩)
    rw [show fderiv ℝ G t = fderiv ℝ (F x) t - fderiv ℝ (F y) t from
      ((hd x hx t ht).hasFDerivAt.sub (hd y hy t ht).hasFDerivAt).fderiv]
    simpa only [Function.uncurry_apply_pair,D,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
      sub_self,norm_zero,max_eq_left (norm_nonneg _)] using h
  have h := (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_fderiv_le hg hdg
    (left_mem_Icc.mpr (hρ.1.trans hρ.2)) hρ
  rw [show G 0 = 0 by simp only [G,h₀ x hx y hy,sub_self],sub_zero,sub_zero,
    Real.norm_eq_abs,abs_of_nonneg hρ.1,mul_right_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hρ.1)
    (norm_nonneg _))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}

omit [DecidableEq ι] in
theorem transfer_at_zero (β : ℝ) (h : ι → ℝ) (z : State ι) (t : ℝ) :
    passiveTransfer β h z 0 t = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  intro p
  rw [passiveTransfer_apply]
  have hu : Passive.Solves 0 (Factors.profile β h z) (fun _ => p.1) (fun _ => p.2) 0 t := by
    intro s _
    simpa using And.intro (hasDerivAt_const s p.1) (hasDerivAt_const s p.2)
  have he := (passiveColumn_solves β h z 0 p 0 t).unique hu
    (Factors.profile_continuous β h z).continuousOn
    (by rw [passiveColumn_zero]) (by rw [passiveColumn_zero]) t Set.right_mem_uIcc
  exact Prod.ext he.1 he.2

open Coupled

theorem cutTransfer_zero (b : Cut r k) (j : Fin 3) (u : Params r) :
    cutTransfer b j (u,0) = Directions.ofPairOp (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  fin_cases j
  · exact congrArg Directions.ofPairOp (transfer_at_zero u.1.1.1 u.1.2 (start u) (b.time 0 u))
  · exact congrArg Directions.ofPairOp (transfer_at_zero u.1.1.1 u.1.2 (start u) (b.time 1 u))
  · exact congrArg Directions.ofPairOp
      (transfer_at_zero u.1.1.1 u.1.2 (start (b.target u)) (b.time 2 u))

theorem compact_transfer {S : Set (Params r)} {j : Fin 3} (hS : IsCompact S)
    (hs : S ⊆ b.source j) (L : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ S, ∀ y ∈ S, ∀ ρ ∈ Icc 0 L,
      ‖cutTransfer b j (x,ρ) - cutTransfer b j (y,ρ)‖ ≤ C * ρ * ‖x-y‖ := by
  refine frequency_gain hS (fun x ρ => cutTransfer b j (x,ρ)) ?_ ?_
  · exact fun z hz => (smooth_step (b := b) (j := j) (z := z) (hs hz.1)).snd
  · intro x _ y _
    rw [cutTransfer_zero,cutTransfer_zero]

end Kirchhoff.Weights.CutReference
