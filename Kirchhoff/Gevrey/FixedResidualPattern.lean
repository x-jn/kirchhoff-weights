module

public import Kirchhoff.Gevrey.FixedResidualCut
public import Kirchhoff.Gevrey.Pattern

@[expose] public section

/-!
# Active forcing for a fixed pattern

One constant bounds the full nonlinear residual by the square of the
tube amplitude on every active row. Exterior rows carry the additional
profile weight. All constants and thresholds precede the truncation,
rounded frequencies, waiting array, stopping times and trial input.

Adapted from Jianuo Xu, `Cascade/TrialEdgeRoute`, `Cascade/TrialEdgeData`
and `Cascade/TrialSolve`, 4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey

open Cascade Cascade.Trial Cascade.Trial.ArcTable Filter
open Cascade.Gluing (Pair Correction)

namespace FixedResidual

/-- A fixed constant for the quadratic row bound. -/
def factor (C M L α : ℝ) : ℝ := max 1 (max (C + M) (Active.loss C M L α))

theorem Comparisons.quadratic
    {N : ℕ} {w : ℕ → ℕ} {K : Type*}
    {kind : Wiring.Edge N → K} {S : K → Type*} [∀ k, Fintype (S k)]
    {I : ∀ k, S k} {hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val}
    {D : Data N w Pair} {F : Active.Maps S}
    {β E C M L μ ε : ℝ} {ω : Mode N → ℝ} {scale : ℕ → ℝ} {τ : Active.Stops N w}
    {x : Table N w Pair}
    (h : Comparisons I hc D F β E ω scale τ C M x)
    (hx : x ∈ D.box) (hε : 0 ≤ ε) (huε : ε ≤ 1) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hα : 0 ≤ D.α) (hμ : D.α ≤ μ) (hδ : D.δ = fun _ => ε)
    (ht : Active.TailDecay I hc D μ L) :
    Wiring.ResidualBound I D.α 0 0 (forcing I hc D F β E ω scale τ x)
      (factor C M L D.α * ε ^ 2) := by
  rw [pow_two, ← mul_assoc]
  exact h.residualBound hx hε huε hM hL hα hμ hδ ht
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε)
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε)

end FixedResidual

namespace Pattern

open Cascade.EdgeTypes Cascade.EdgeSampling
open FixedResidual (ArcEstimates Flights)

variable {B : Box} {K N J R : ℕ} {w : ℕ → ℕ}
  (p : Pattern B K)
  {ω : Mode N → ℝ} {scale : ℕ → ℝ} {nominal time : Active.Stops N w}

def residual (J R : ℕ) (ω : Mode N → ℝ) (scale : ℕ → ℝ) (time : Active.Stops N w) :
    Table N w Pair → Wiring.Table w (kind (N := N) p.p p.tag) EdgeTypes.S :=
  FixedResidual.forcing I (kind_card p.p p.tag) (p.data J R N w)
    p.familyMap B.β B.E ω scale time

theorem residual_along (J R N : ℕ) (w : ℕ → ℕ) :
    Active.Along I (kind_card p.p p.tag) (p.data J R N w) p.familyMap p.jac :=
  Reference.along (kind := kind (N := N) p.p p.tag) (z := fun k i => p.x k i)
    (F := p.familyMap) (A := p.jac)
    I (kind_card p.p p.tag) (fun k i => (p.family.orbit k).along i)

theorem residual_continuous (ω : Mode N → ℝ) (scale : ℕ → ℝ)
    (ht : ∀ s t, Step s t → ContinuousOn (fun y => time y s) (p.data J R N w).box) :
    Continuous (fun y : (p.data J R N w).box => p.residual J R ω scale time y.val) :=
  FixedResidual.forcing_continuous I (kind_card p.p p.tag) (p.data J R N w)
    p.familyMap B.β B.E ω scale ht

theorem residual_continuousOn (ω : Mode N → ℝ) (scale : ℕ → ℝ)
    (ht : ∀ s t, Step s t → ContinuousOn (fun y => time y s) (p.data J R N w).box) :
    ContinuousOn (p.residual J R ω scale time) (p.data J R N w).box :=
  continuousOn_iff_continuous_domRestrict.mpr (p.residual_continuous ω scale ht)

variable {y : Table N w Pair} {u : Wiring.Table w (kind (N := N) p.p p.tag) EdgeTypes.S}
  {s t : Node N w}

theorem residual_correction
    (hr : Wiring.Recurrence p.jac (p.residual J R ω scale time y) u)
    (h : Step s t) :
    ∃ C : Correction (Mode N),
      (∀ i, i ∈ C.active ↔ i.val ∈ activeAt (edge s)) ∧
      C.LinearStep (markMode s) (markMode t) (y s) (fixedArc B.β B.E ω scale y s (time y s)) ∧
      C.Fixed (markMode s) (markMode t)
        (Active.corrected I (kind_card p.p p.tag) (p.data J R N w) u s)
        (Active.corrected I (kind_card p.p p.tag) (p.data J R N w) u t) :=
  FixedResidual.correction (p.residual_along J R N w) hr h

theorem residual_stepControl
    (hf : Flights B.β B.E B.a B.L B.U (B.d/2) B.D B.d B.d (B.d/2)
      (Scale.eps J) p.freq ω scale (p.data J R N w) nominal time)
    (hy : y ∈ (p.data J R N w).box)
    (hr : Wiring.Recurrence p.jac (p.residual J R ω scale time y) u)
    (h : Step s t) :
    FixedStepControl B.β B.E (B.d/2) B.D ω scale y
      (Active.corrected I (kind_card p.p p.tag) (p.data J R N w) u) s t (time y s) :=
  (hf y hy s t h).stepControl B.hd (p.residual_correction hr h)

/-- The square gain holds with one constant on the entire family of boxes. -/
theorem eventually_quadratic_residual :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ J : ℕ in atTop,
      ∀ {R N : ℕ} {w : ℕ → ℕ} {ω : Mode N → ℝ} {scale : ℕ → ℝ}
        {nominal time : Active.Stops N w},
      (∀ s t, Step s t → ∀ y, nominal y s = trialClock B.β B.E B.a B.f B.g p.b p.tag p.cuts y s) →
      ArcEstimates B.β B.E B.a B.L B.U B.D B.d (Scale.eps J) p.freq ω scale (p.data J R N w) →
      Flights B.β B.E B.a B.L B.U (B.d/2) B.D B.d B.d (B.d/2)
        (Scale.eps J) p.freq ω scale (p.data J R N w) nominal time →
      ∀ y ∈ (p.data J R N w).box,
      Wiring.ResidualBound I B.α 0 0 (p.residual J R ω scale time y) (D * Scale.eps J ^ 2) := by
  obtain ⟨L, hL, hconv⟩ := converges p.family.continued p.family.rate
  obtain ⟨C, r, _, hr, hreg⟩ := regular p.family.continued
  have hsmall := p.family.reduce_radius B.hd.le (min_le_left B.d r)
  have hreg' (k) := (hreg k).mono (le_refl C) (min_le_right B.d r)
  let M := cost B.β B.E B.a B.U B.D B.d B.L B.d
  have hM : 0 ≤ M := le_max_left ..
  refine ⟨FixedResidual.factor C M L B.α, le_max_left .., ?_⟩
  filter_upwards [FixedResidual.eventually_errors B.β B.E B.a B.U B.D B.d B.hL B.hd B.hd
    (lt_min B.hd hr)] with J herr
  intro R N w ω scale nominal time ht he hf y hy
  have hcomp := FixedResidual.family_comparisons (data := p.data J R N w) hsmall
    B.ha₀ B.hd B.hd B.hα.le rfl (Scale.eps_pos J).le herr hreg' rfl ht he hf y hy
  have htail : Active.TailDecay I (kind_card p.p p.tag) (p.data J R N w) B.μ L :=
    Reference.tails I (kind_card p.p p.tag) p.family.left p.family.right hconv
  exact hcomp.quadratic hy (Scale.eps_pos J).le (Scale.eps_le_one J)
    hM hL B.hα.le B.hαμ.le rfl htail

/-- Any prescribed relative tolerance is attained before solving the
finite equations and independently of the length of the table. -/
theorem eventually_residual {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ J : ℕ in atTop,
      ∀ {R N : ℕ} {w : ℕ → ℕ} {ω : Mode N → ℝ} {scale : ℕ → ℝ}
        {nominal time : Active.Stops N w},
      (∀ s t, Step s t → ∀ y, nominal y s = trialClock B.β B.E B.a B.f B.g p.b p.tag p.cuts y s) →
      ArcEstimates B.β B.E B.a B.L B.U B.D B.d (Scale.eps J) p.freq ω scale (p.data J R N w) →
      Flights B.β B.E B.a B.L B.U (B.d/2) B.D B.d B.d (B.d/2)
        (Scale.eps J) p.freq ω scale (p.data J R N w) nominal time →
      ∀ y ∈ (p.data J R N w).box,
      Wiring.ResidualBound I B.α 0 0 (p.residual J R ω scale time y) (ρ * Scale.eps J) := by
  obtain ⟨D, _, hD⟩ := p.eventually_quadratic_residual
  filter_upwards [hD, Scale.eventually_eps D hρ] with J hJ hsmall
  intro R N w ω scale nominal time ht he hf y hy e i hi j
  refine (hJ ht he hf y hy e i hi j).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Wiring.width_pos ..).le
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall (Scale.eps_pos J).le

#print axioms residual_continuousOn
#print axioms residual_stepControl
#print axioms eventually_quadratic_residual
#print axioms eventually_residual

end Pattern
end Kirchhoff.Gevrey
