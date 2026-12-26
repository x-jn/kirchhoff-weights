module

public import Damping.TerminalSingularity
public import Damping.PowersCorollaries
public import Damping.PowersEquivalences

@[expose] public section

/-!
# Gevrey threshold on a trajectory extracted from finite approximations

The finite approximations and their initial moments are explicit inputs.
No negative implication or assumption on the limiting solution is used.
The physical conclusions, loss estimate and Gevrey boundary all refer
to the very same trajectory.
-/

noncomputable section

open Set Real MeasureTheory Kirchhoff Filter
open scoped Topology

namespace Damping.Terminal.Approximation

open Damping.String

variable {β E δ σ : ℝ} {P : Approximation β E (Powers.power δ σ)}

theorem Trajectory.power_of_moments (S : P.Trajectory)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hm : P.Moments (LogWeights.weight σ)) :
    LogWeights.SupercriticalString δ σ (unweight S.displacement 0) (slots S.speed 0)
      S.time (unweight S.displacement) (slots S.speed) ∧
    PhysicalSingularity (Powers.power δ σ) (LogWeights.weight σ)
      S.time ((E/2)/β) S.field ∧
    (∀ s r : ℝ, 0 < s → 0 < r →
      (LogWeights.Moment (S.field 0) (velocity S.field 0) s r ↔ Powers.critical σ < s)) ∧
    ∀ J : Set ℝ, J.OrdConnected → S.time ∈ J →
      ¬ ∃ u v, Solves (Powers.power δ σ) J
        (unweight S.displacement 0) (slots S.speed 0) u v := by
  have hγ := (Powers.regular_iff hδ hσ).mpr (show σ < 1/2 by linarith)
  obtain ⟨G,hG,hg⟩ := damping_bound_of_regular hγ
  obtain ⟨hs,_,hb,_,hphys⟩ := S.singularity hG hg
    (fun n => hγ.2.1 _ (freq_pos n).le) hm
  have h := LogWeights.physical_of_solution hδ hσ hlt (S.allWeights hm) hs hb
  refine ⟨h,hphys,fun s r h₁ h₂ => h.moment_iff_of_global hδ h₁ h₂
    (Powers.every_gevrey_global hδ hσ hlt),?_⟩
  exact fun _ hJ hT => Friction.no_extension (fun n => hγ.2.1 n (Nat.cast_nonneg _))
    hs hb hJ hT

/-- One application of compactness suffices for all orders. The
quarter-energy bound is imposed on the actual dissipated energy. -/
theorem power_of_sparse (P : Approximation β E (Powers.power δ σ))
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (h : P.SparseBound (LogWeights.weight σ)) :
    ∃ S : P.Trajectory,
      PhysicalSingularity (Powers.power δ σ) (LogWeights.weight σ) S.time ((E/2)/β) S.field ∧
      (∀ s r : ℝ, 0 < s → 0 < r →
        (LogWeights.Moment (S.field 0) (velocity S.field 0) s r ↔ Powers.critical σ < s)) ∧
      NoStrongTrace S.field S.time ∧
      IntegrableOn (spatialPower (Powers.power δ σ) S.field) (Ico 0 S.time) ∧
      ∃ L ∈ Icc (3 * (E / β^2) / 4) (E / β^2),
        Tendsto (doubledEnergy S.field) (𝓝[<] S.time) (𝓝 L) ∧
        L + 4 * (∫ s in Ico 0 S.time, spatialPower (Powers.power δ σ) S.field s) = E / β^2 ∧
        4 * (∫ s in Ico 0 S.time, spatialPower (Powers.power δ σ) S.field s) ≤ (E / β^2) / 4 := by
  obtain ⟨S⟩ := P.extract
  have hγ := (Powers.regular_iff hδ hσ).mpr (show σ < 1/2 by linarith)
  have hφ : Weight (LogWeights.weight σ) :=
    ⟨LogWeights.weight_mono hlt.le,fun _ hx => LogWeights.weight_nonneg hx⟩
  have hm := h.moments hγ hφ (LogWeights.weight_dini hδ hσ hlt)
  obtain ⟨_,hphys,hex,_⟩ := S.power_of_moments hδ hσ hlt hm
  exact ⟨S,hphys,hex,hphys.noTrace,S.lifetime hphys⟩

end Damping.Terminal.Approximation
