module

public import Weights.OldBridge
public import Kirchhoff.Cascade.CutWindows

@[expose] public section

/-!
# A whole period along a marked branch

The target frame is used for the right tail. Time and normalized
coefficient are Lipschitz on any compact subset of the branch,
including subsets that are disconnected.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Modal Modal.Mark Filter Set Metric
open scoped ContDiff NNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}

def branchPeriod (a : Branch r k) (z : Params r) : Period :=
  modalPeriod z.1.1.1 z.1.2 (start z) (a.time z)

def cutPeriod (b : Cut r k) : Fin 3 → Params r → Period
  | 0 => branchPeriod b.left
  | 1 => branchPeriod b.fly
  | _ => fun z => branchPeriod b.right (b.target z)

def periodPair {Z : Type*} (f : Z → Period) (u : Z × ℝ) : ℝ × ℝ :=
  ((f u.1).duration, (f u.1).curve u.2)

theorem smooth_branch {a : Branch r k} {u : Params r × ℝ} (hu : u.1 ∈ a.source) :
    ContDiffAt ℝ 1 (periodPair (branchPeriod a)) u := by
  have ht : ContDiffAt ℝ ∞ (fun w : Params r × ℝ => a.time w.1) u :=
    (a.contDiffAt_time hu).comp u contDiffAt_fst
  refine (ht.of_le (by simp)).prodMk ?_
  have hv : ContDiffAt ℝ ∞
      (fun w : Params r × ℝ => arc w.1 (a.time w.1 * w.2)) u := by
    have hh := (contDiffAt_arc (a.valid hu) (a.time u.1 * u.2)).comp u
      (contDiffAt_fst.prodMk (ht.mul contDiffAt_snd))
    simpa only [Function.comp_def] using hh
  have hc := (contDiff_coeff (ι := ι) 0 1).contDiffAt.comp u (hv.of_le (by simp))
  have hβ : ContDiffAt ℝ 1 (fun w : Params r × ℝ => w.1.1.1.1) u := by fun_prop
  simp only [Function.comp_def, coeff, zero_add] at hc
  exact hβ.add hc

theorem smooth_cut {b : Cut r k} {j : Fin 3} {u : Params r × ℝ} (hu : u.1 ∈ b.source j) :
    ContDiffAt ℝ 1 (periodPair (cutPeriod b j)) u := by
  fin_cases j
  · exact smooth_branch (a := b.left) (u := u) hu.1
  · exact smooth_branch (a := b.fly) (u := u) hu.1
  · have ht : ContDiffAt ℝ ∞ (fun w : Params r × ℝ => (b.target w.1,w.2)) u :=
      (b.smooth_target.contDiffAt.comp u contDiffAt_fst).prodMk contDiffAt_snd
    have hc := (smooth_branch (a := b.right) (u := (b.target u.1,u.2)) hu.1).comp u
      (ht.of_le (by simp))
    exact hc


theorem compact_periods {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Z → Period} {S : Set Z} (hS : IsCompact S)
    (h : ∀ u : Z × ℝ, u.1 ∈ S → ContDiffAt ℝ 1 (periodPair f) u) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ S, ∀ y ∈ S, Period.Close (f x) (f y) (C * dist x y) := by
  have hl : LocallyLipschitzOn (S ×ˢ Icc (0:ℝ) 1) (periodPair f) := by
    intro u hu
    obtain ⟨C,t,ht,hC⟩ := (h u hu.1).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hC⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact (hS.prod isCompact_Icc)
  filter_upwards [eventually_ge_atTop (L:ℝ)] with C hC x hx y hy
  have hh (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      max |(f x).duration - (f y).duration| |(f x).curve u - (f y).curve u| ≤ C * dist x y := by
    have hd := hL.dist_le_mul (x,u) ⟨hx,hu⟩ (y,u) ⟨hy,hu⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
      Real.dist_eq, Real.dist_eq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right hC dist_nonneg)
  exact ⟨(max_le_iff.mp (hh 0 (left_mem_Icc.mpr zero_le_one))).1,
    fun u hu => (max_le_iff.mp (hh u hu)).2⟩

theorem compact_cut {b : Cut r k} {j : Fin 3} {S : Set (Params r)}
    (hS : IsCompact S) (h : S ⊆ b.source j) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ S, ∀ y ∈ S,
      Period.Close (cutPeriod b j x) (cutPeriod b j y) (C * dist x y) :=
  compact_periods hS (fun _ hu => smooth_cut (h hu))

end Kirchhoff.Weights.Old
