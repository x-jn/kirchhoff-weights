module

public import Damping.TerminalData

@[expose] public section

/-!
# Uniform estimates for the stopped finite flows

The finite motions are needed only through their respective terminal times.
Outside this interval the extensions are constant. No equation is imposed on
either extension after the last node. Adapted from Jianuo Xu,
Kirchhoff/Gevrey/FixedTerminalData.lean, ce2beb3e420baa4b9fc26f1520cacfe27ef0c743 (CC BY 4.0).
-/

noncomputable section
namespace Damping.Terminal.Approximation

open Kirchhoff Set Filter
open Kirchhoff.Duration Kirchhoff.Analysis.Limit
open scoped Topology NNReal

variable {β E : ℝ} {γ : ℝ → ℝ} (P : Approximation β E γ)

include P in
theorem energy_pos : 0 < E := by linarith [P.hE, P.hβ.1]

include P in
theorem energy_le : E ≤ 1 := by linarith [P.hE, P.hβ.2]

theorem square : Summable (fun n => P.A n ^ 2) :=
  summable_sq (show Summable P.A by simpa using P.rapid 0)

def finish (N : ℕ) : ℝ := start (P.d N) N

theorem nonneg_d (N j : ℕ) : 0 ≤ P.d N j := by
  rcases lt_or_ge j N with hj | hj
  · exact (P.lo_pos j).le.trans (P.duration N j hj).1
  · exact (P.stopped N j hj).ge

theorem mono_start (N : ℕ) : Monotone (start (P.d N)) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [start_succ]
  exact le_add_of_nonneg_right (P.nonneg_d _ _)

theorem start_nonneg (N j : ℕ) : 0 ≤ start (P.d N) j := by
  simpa using P.mono_start N (Nat.zero_le j)

theorem finish_nonneg (N : ℕ) : 0 ≤ P.finish N := P.start_nonneg N N

theorem interval_subset (N j : ℕ) (hj : j < N) :
    Icc (start (P.d N) j) (start (P.d N) (j+1)) ⊆ Icc 0 (P.finish N) :=
  Icc_subset_Icc (P.start_nonneg _ _) (P.mono_start N hj)

theorem strain_nonneg (Y : ℝ → ℕ → ℝ) (t : ℝ) : 0 ≤ modalStrain Y t :=
  tsum_nonneg (fun _ => sq_nonneg _)

include P in
/-- At this normalization both squared norms are at most one. -/
theorem strain_bounds {X V : ℝ → ℕ → ℝ} {t : ℝ} (h : modalEnergy β X V t ≤ E) :
    modalStrain X t ≤ 1 ∧ modalStrain V t ≤ 1 := by
  have hx := strain_nonneg X t
  have hv := strain_nonneg V t
  have hb := P.hβ.1
  unfold modalEnergy at h
  constructor
  · by_contra! hg
    nlinarith [P.hE, mul_nonneg hb.le (sub_nonneg.mpr hg.le),
      sq_nonneg (modalStrain X t - 1)]
  · nlinarith [P.energy_le, mul_nonneg hb.le hx, sq_nonneg (modalStrain X t)]

theorem component_bounds (N : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (P.finish N)) (n : ℕ) :
    |P.X N t n| ≤ 1 ∧ |P.V N t n| ≤ 1 := by
  obtain ⟨F,hF⟩ := P.support N
  have aux {Y : ℝ → ℕ → ℝ} (h : ∀ i ∉ F, Y t i = 0)
      (hb : modalStrain Y t ≤ 1) : |Y t n| ≤ 1 := by
    have hs : Summable (fun i => Y t i ^ 2) := by
      apply summable_of_ne_finset_zero (s := F)
      intro i hi
      simp [h i hi]
    have hn : Y t n ^ 2 ≤ modalStrain Y t := hs.le_tsum n (fun _ _ => sq_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Y t n + 1), sq_nonneg (Y t n - 1)]
  obtain ⟨hx,hv⟩ := P.strain_bounds (P.upper N t ht)
  exact ⟨aux (fun i hi => (hF t ht i hi).1) hx, aux (fun i hi => (hF t ht i hi).2) hv⟩

def Xc (N : ℕ) (t : ℝ) : ℕ → ℝ :=
  P.X N (projIcc 0 (P.finish N) (P.finish_nonneg N) t)

def Vc (N : ℕ) (t : ℝ) : ℕ → ℝ :=
  P.V N (projIcc 0 (P.finish N) (P.finish_nonneg N) t)

theorem Xc_eq {N : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (P.finish N)) :
    P.Xc N t = P.X N t := by rw [Xc, projIcc_of_mem _ ht]

theorem Vc_eq {N : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (P.finish N)) :
    P.Vc N t = P.V N t := by rw [Vc, projIcc_of_mem _ ht]

theorem bounded (N : ℕ) (t : ℝ) (n : ℕ) :
    |P.Xc N t n| ≤ 1 ∧ |P.Vc N t n| ≤ 1 :=
  P.component_bounds N (projIcc 0 (P.finish N) (P.finish_nonneg N) t).property n

theorem lipschitz_X (n : ℕ) :
    ∃ L : ℝ≥0, ∀ N, LipschitzWith L (fun t => P.Xc N t n) := by
  have hf : 0 ≤ freq n := by unfold freq; positivity
  let L : ℝ≥0 := ⟨freq n,hf⟩
  refine ⟨L,fun N => ?_⟩
  have h : LipschitzOnWith L (fun t => P.X N t n) (Icc 0 (P.finish N)) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t => freq n * P.V N t n) (fun t ht => P.dx N t ht n)
    intro t ht
    change ‖freq n * P.V N t n‖ ≤ freq n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (P.component_bounds N ht n).2 hf
  have h' := h.to_restrict.comp (LipschitzWith.projIcc (P.finish_nonneg N))
  rw [mul_one] at h'
  exact h'

theorem lipschitz_V (n : ℕ) :
    ∃ L : ℝ≥0, ∀ N, LipschitzWith L (fun t => P.Vc N t n) := by
  have hf : 0 ≤ freq n := by unfold freq; positivity
  have hb := P.hβ.1
  let g := 2 * Real.sqrt β * γ (freq n)
  let L : ℝ≥0 := ⟨freq n * (β + 1) + |g|,by positivity⟩
  refine ⟨L,fun N => ?_⟩
  have h : LipschitzOnWith L (fun t => P.V N t n) (Icc 0 (P.finish N)) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t => -freq n * (β + modalStrain (P.X N) t) * P.X N t n - g * P.V N t n)
      (fun t ht => P.dv N t ht n)
    intro t ht
    have hc := add_nonneg hb.le (strain_nonneg (P.X N) t)
    change ‖-freq n * (β + modalStrain (P.X N) t) * P.X N t n - g * P.V N t n‖ ≤
      freq n * (β + 1) + |g|
    rw [Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hf,abs_of_nonneg hc]
      simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left
        (add_le_add_right (P.strain_bounds (P.upper N t ht)).1 β) hf)
        (P.component_bounds N ht n).1 (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (P.component_bounds N ht n).2
        (abs_nonneg g)
  have h' := h.to_restrict.comp (LipschitzWith.projIcc (P.finish_nonneg N))
  rw [mul_one] at h'
  exact h'

end Damping.Terminal.Approximation
