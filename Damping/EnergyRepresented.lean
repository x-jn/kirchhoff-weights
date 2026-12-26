module

public import Damping.EnergyLifetime
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Energy in the original Hilbert space

Given the spectral representation, lift the two multipliers ω and √g
on the actual displacement and velocity. This converts the integral
identity into an identity of norms in the original space. The proof
only uses surjectivity and preservation of the norm, so it applies to
real or complex spectral isometries, using the real inner product for
the scalar evolution.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Damping.Energy

variable {E Y H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] [NormedAddCommGroup H]
  {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u v : ℝ → Y → E} {u₀ v₀ : Y → E} {J : Set ℝ} {a G : ℝ}

theorem norm_sq_represented {U : H → Lp E 2 ν} (hU : ∀ z : H, ‖U z‖ = ‖z‖)
    {p : Y → E} {x : H} (hp : ⇑(U x) =ᵐ[ν] p) :
    ‖x‖ ^ 2 = ∫ y, ‖p y‖ ^ 2 ∂ν := by
  rw [← hU x, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp] with y hy
  rw [hy, real_inner_self_eq_norm_sq]

omit [InnerProductSpace ℝ E] in
private theorem lift_observable {U : H → Lp E 2 ν} (honto : Function.Surjective U)
    (p : ℝ → Y → E) (hp : ∀ t ∈ J, MemLp (p t) 2 ν) :
    ∃ z : ℝ → H, ∀ t ∈ J, ⇑(U (z t)) =ᵐ[ν] p t := by
  have hex : ∀ t ∈ J, ∃ z : H, ⇑(U z) =ᵐ[ν] p t := by
    intro t ht
    obtain ⟨z, hz⟩ := honto ((hp t ht).toLp (p t))
    refine ⟨z, ?_⟩
    rw [hz]
    exact (hp t ht).coeFn_toLp
  choose! z hz using hex
  exact ⟨z, hz⟩

private theorem sqrt_loss_sq {z : ℝ} (hz : 0 ≤ z) (w : E) :
    ‖Real.sqrt z • w‖ ^ 2 = z * ‖w‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hz]

/-- The square of the norm of the velocity after the square-root
damping multiplier is exactly the velocity loss. -/
theorem norm_sq_sqrt_loss {U : H → Lp E 2 ν} (hU : ∀ z : H, ‖U z‖ = ‖z‖)
    {p : Y → E} {x : H} (hg : ∀ y, 0 ≤ g y)
    (hp : ⇑(U x) =ᵐ[ν] (fun y => Real.sqrt (g y) • p y)) :
    ‖x‖ ^ 2 = ∫ y, g y * ‖p y‖ ^ 2 ∂ν := by
  rw [norm_sq_represented hU hp]
  exact integral_congr_ae (Eventually.of_forall fun y => sqrt_loss_sq (hg y) _)

/-- The damping multiplier need only be Borel with at most linear growth.
No frequency is excluded. In particular the velocity loss includes the
kernel, even though the displacement there contributes zero strain. -/
theorem represented_balance (h : Local.IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hG : 0 ≤ G)
    (hgG : ∀ y, g y ≤ G * (1 + ω y)) (hm : ContinuousOn m (Ici 0))
    (U : H → Lp E 2 ν) (honto : Function.Surjective U) (hU : ∀ z : H, ‖U z‖ = ‖z‖)
    (V : ℝ → H) (hV : ∀ t ∈ J, ⇑(U (V t)) =ᵐ[ν] v t) :
    ∃ X W : ℝ → H,
      (∀ t ∈ J, ⇑(U (X t)) =ᵐ[ν] (fun y => ω y • u t y)) ∧
      (∀ t ∈ J, ⇑(U (W t)) =ᵐ[ν] (fun y => Real.sqrt (g y) • v t y)) ∧
      (‖V a‖ ^ 2 + potential m (‖X a‖ ^ 2) = total ν ω m u₀ v₀) ∧
      ContinuousOn (fun r => ‖W r‖ ^ 2) J ∧
      (∀ t ∈ J, HasDerivWithinAt (fun r => ‖V r‖ ^ 2 + potential m (‖X r‖ ^ 2))
        (-4 * ‖W t‖ ^ 2) J t) ∧
      ∀ s ∈ J, ∀ t ∈ J, s ≤ t →
        IntervalIntegrable (fun r => ‖W r‖ ^ 2) volume s t ∧
        ‖V t‖ ^ 2 + potential m (‖X t‖ ^ 2) + 4 * (∫ r in s..t, ‖W r‖ ^ 2) =
          ‖V s‖ ^ 2 + potential m (‖X s‖ ^ 2) := by
  have hx (t : ℝ) (ht : t ∈ J) : MemLp (fun y => ω y • u t y) 2 ν :=
    (memLp_two_iff_integrable_sq_norm (hmω.aestronglyMeasurable.smul
      (h.domain t ht).measU)).mpr (integrable_xsq (h.domain t ht) hω hmω)
  have hw (t : ℝ) (ht : t ∈ J) : MemLp (fun y => Real.sqrt (g y) • v t y) 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm
      (hmg.sqrt.aestronglyMeasurable.smul (h.domain t ht).measV)).mpr
    exact (integrable_gvsq (h.domain t ht) hg hmg hgG).congr
      (Eventually.of_forall fun y => (sqrt_loss_sq (hg y) _).symm)
  obtain ⟨X, hX⟩ := lift_observable honto (fun t y => ω y • u t y) hx
  obtain ⟨W, hW⟩ := lift_observable honto (fun t y => Real.sqrt (g y) • v t y) hw
  have hE (t : ℝ) (ht : t ∈ J) :
      ‖V t‖ ^ 2 + potential m (‖X t‖ ^ 2) = total ν ω m (u t) (v t) := by
    rw [norm_sq_represented hU (hV t ht), norm_sq_represented hU (hX t ht)]
    rfl
  have hP (t : ℝ) (ht : t ∈ J) :
      ‖W t‖ ^ 2 = ∫ y, g y * ‖v t y‖ ^ 2 ∂ν :=
    norm_sq_sqrt_loss (p := v t) hU hg (hW t ht)
  have hpc : ContinuousOn (fun r => ‖W r‖ ^ 2) J :=
    (continuousOn_velocity_loss h hω hmω hg hmg hG hgG).congr hP
  have hd (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt
      (fun r => ‖V r‖ ^ 2 + potential m (‖X r‖ ^ 2)) (-4 * ‖W t‖ ^ 2) J t := by
    rw [hP t ht]
    exact (hasDerivWithinAt_total h hJ hω hmω hg hmg hG hgG hm ht).congr_of_mem hE ht
  refine ⟨X, W, hX, hW, (hE a h.start).trans (total_initial h), hpc, hd, ?_⟩
  intro s hs t ht hst
  exact ⟨ContinuousOn.intervalIntegrable_of_Icc hst (hpc.mono (hJ.out hs ht)),
    loss_identity (F := fun r => ‖V r‖ ^ 2 + potential m (‖X r‖ ^ 2))
      (P := fun r => ‖W r‖ ^ 2) hJ hs ht hst hd hpc⟩

end Damping.Energy
