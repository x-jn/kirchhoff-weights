module

public import Unified.ForecastPatches
public import Weights.CutJointBox

@[expose] public section

/-!
# The marked forecast uses the existing common ball

The control on every perturbed mark of the joint cut family already
includes smoothness and the section equations. Passing to the compact
image gives the patch used by the forecast, at exactly the same radius.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Forecast.Native Metric Set
open scoped ContDiff

variable {a f g β E ρ τ : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B V y T} {X : Four m P}

theorem marked_patches (H : JointRoom X ρ τ) : Patches m a f g ρ := by
  intro j
  let k := vertex a f g j
  have h (q : ℝ × ℝ) (z : Profile.Quad)
      (hs : (q,z) ∈ closedBall ((β,E),(1:Profile.Quad)) ρ) :
      let p := point a f g j (q,z)
      0 < p.1.1 ∧ ContDiffAt ℝ ∞ (m.state k) p ∧ ContDiffAt ℝ ∞ (m.period k) p ∧
        MarkAt (B k.1) p (m.state k p) (m.period k p) := by
    rw [mem_closedBall,Prod.dist_eq] at hs
    obtain ⟨hq,hz⟩ := max_le_iff.mp hs
    have hb : 0 < q.1 := by
      rw [Prod.dist_eq,Real.dist_eq] at hq
      linarith only [H.beta,(abs_le.mp (max_le_iff.mp hq).1).1]
    have hu := H.marks q (mem_closedBall.mpr hq) z (mem_closedBall.mpr hz) j false
    simp only [normalized,input,nominalRates,anchor_rates] at hu
    exact ⟨hb,hu.1,hu.2.1,hu.2.2.1⟩
  refine ⟨(isCompact_closedBall ..).image (continuous_point a f g j),?_,?_,?_,?_⟩
  · rintro _ ⟨⟨q,z⟩,hs,rfl⟩
    exact (h q z hs).1
  · rintro _ ⟨⟨q,z⟩,hs,rfl⟩
    exact (h q z hs).2.1
  · rintro _ ⟨⟨q,z⟩,hs,rfl⟩
    exact (h q z hs).2.2.1
  · rintro _ ⟨⟨q,z⟩,hs,rfl⟩
    exact (h q z hs).2.2.2

end Kirchhoff.Unified.Select
