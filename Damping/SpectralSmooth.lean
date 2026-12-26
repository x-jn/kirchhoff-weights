module

public import Damping.SpectralStrong
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Smoothness in every operator graph

Induction is simultaneous over all rapidly summable solutions at one
coefficient. The force uses the same equation after multiplication
by the stiffness and by the damping. The new regularity of the
coefficient follows from the half-power displacement norm.
-/

noncomputable section
namespace Damping.Clusters.Windows
open MeasureTheory Set Filter
open scoped ContDiff

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ} (S : Windows ι U ξ)

private def LinearRegularity (J : Set ℝ) (γ c : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ f g : ℝ → S.Profile, S.Rapid J f → S.Rapid J g → S.Solves J γ c f g →
    ContDiffOn ℝ n (fun t => S.total (f t)) J ∧
    ContDiffOn ℝ n (fun t => S.total (g t)) J

variable {S} {J : Set ℝ} {γ c : ℝ → ℝ} {β : ℝ} {u v : ℝ → S.Profile}

private theorem step_smooth {n : ℕ} {f g : ℝ → H} (hJ : UniqueDiffOn ℝ J)
    (hd : ∀ t ∈ J, HasDerivWithinAt f (g t) J t)
    (hc : ContDiffOn ℝ n g J) : ContDiffOn ℝ (↑(n+1 : ℕ)) f J := by
  rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hJ]
  refine ⟨fun t ht => (hd t ht).differentiableWithinAt, by simp,?_⟩
  exact hc.congr fun t ht => (hd t ht).derivWithin (hJ t ht)

variable [CompleteSpace H] [Countable ι]

private theorem linear_succ {n : ℕ} (hJ : J.OrdConnected) (hU : UniqueDiffOn ℝ J)
    (hγ : RegularDamping γ) (hc : ContDiffOn ℝ n c J)
    (hr : S.LinearRegularity J γ c n) : S.LinearRegularity J γ c (n+1) := by
  intro f g hf hg hs
  have hh := hr _ _ hf hg hs
  have ha := hr _ _ (hf.weighted zero_le_one) (hg.weighted zero_le_one) (hs.weighted 1)
  have hd := hr _ _ (hf.damped hγ) (hg.damped hγ) (hs.damped hγ)
  refine ⟨step_smooth hU (hs.displacement_deriv hJ hf hg) hh.2, ?_⟩
  have hF : ContDiffOn ℝ n (fun t => S.force hγ (c t) (f t) (g t)) J :=
    (hc.neg.smul ha.1).sub (contDiffOn_const.smul hd.2)
  exact step_smooth hU (hs.velocity_deriv hJ hγ hc.continuousOn hf hg) hF

private theorem linear_all (hs : S.Solves J γ c u v) (hJ : J.OrdConnected)
    (hU : UniqueDiffOn ℝ J) (hγ : RegularDamping γ) (hu : S.Rapid J u) (hv : S.Rapid J v)
    (hc : EqOn c (fun t => β + ‖S.powerTotal (1/2) (u t)‖^2) J) (n : ℕ) :
    S.LinearRegularity J γ c n ∧ ContDiffOn ℝ n c J := by
  have hhalf : 0 ≤ (1/2 : ℝ) := by norm_num
  have step (k : ℕ) (h : S.LinearRegularity J γ c k) : ContDiffOn ℝ k c J := by
    have hB := h _ _ (hu.weighted hhalf) (hv.weighted hhalf) (hs.weighted (1/2))
    have hC : ContDiffOn ℝ k (fun t => β + ‖S.powerTotal (1/2) (u t)‖^2) J :=
      contDiffOn_const.add (hB.1.norm_sq ℝ)
    exact hC.congr hc
  induction n with
  | zero =>
    have H₀ : S.LinearRegularity J γ c 0 := by
      intro f g hf hg _
      rw [Nat.cast_zero, contDiffOn_zero, contDiffOn_zero]
      exact ⟨hf.continuous,hg.continuous⟩
    exact ⟨H₀,step _ H₀⟩
  | succ n ih =>
    have h := linear_succ hJ hU hγ ih.2 ih.1
    exact ⟨h,step _ h⟩

/-- Every real nonnegative power of the same Hilbert solution is smooth,
including at the left endpoint in the relative calculus. -/
theorem Solves.smooth_power (hs : S.Solves J γ c u v) (hJ : J.OrdConnected)
    (hU : UniqueDiffOn ℝ J) (hγ : RegularDamping γ) (hu : S.Rapid J u) (hv : S.Rapid J v)
    (hc : EqOn c (fun t => β + ‖S.powerTotal (1/2) (u t)‖^2) J)
    {q : ℝ} (hq : 0 ≤ q) :
    ContDiffOn ℝ ∞ (fun t => S.powerTotal q (u t)) J ∧
    ContDiffOn ℝ ∞ (fun t => S.powerTotal q (v t)) J := by
  have h n := (linear_all hs hJ hU hγ hu hv hc n).1 _ _ (hu.weighted hq)
    (hv.weighted hq) (hs.weighted q)
  exact ⟨contDiffOn_infty.mpr (fun n => (h n).1), contDiffOn_infty.mpr (fun n => (h n).2)⟩

theorem Solves.smooth_coefficient (hs : S.Solves J γ c u v) (hJ : J.OrdConnected)
    (hU : UniqueDiffOn ℝ J) (hγ : RegularDamping γ) (hu : S.Rapid J u) (hv : S.Rapid J v)
    (hc : EqOn c (fun t => β + ‖S.powerTotal (1/2) (u t)‖^2) J) :
    ContDiffOn ℝ ∞ c J :=
  contDiffOn_infty.mpr fun n => (linear_all hs hJ hU hγ hu hv hc n).2

theorem Solves.smooth (hs : S.Solves J γ c u v) (hJ : J.OrdConnected)
    (hU : UniqueDiffOn ℝ J) (hγ : RegularDamping γ) (hu : S.Rapid J u) (hv : S.Rapid J v)
    (hc : EqOn c (fun t => β + ‖S.powerTotal (1/2) (u t)‖^2) J) :
    ContDiffOn ℝ ∞ (fun t => S.total (u t)) J ∧
    ContDiffOn ℝ ∞ (fun t => S.total (v t)) J := by
  simpa only [powerTotal,weighted_zero] using
    hs.smooth_power hJ hU hγ hu hv hc (le_refl 0)

end Damping.Clusters.Windows
