module

public import Unified.InverseShot
public import Unified.InverseSchedule
public import Unified.BootstrapTrial

@[expose] public section

/-!
# Constants of the simultaneous extension

The energy radius is fixed before the active radius. The estimate
for a solved orbit uses its own defect constant. Its resulting bound
D is available before choosing B below.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors
open Cascade.UniformInverse (Layout Operator)
open Cascade.Trial.Active (Periods)
open Weights.Inverse Filter

section Inverse

variable {K : Type} {S : K → Type} [∀ k, Fintype (S k)] {M : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k}
    {A : ∀ k, ℤ → Operator (S k)} {F G : Periods S}
    {a α C κ κ' : ℝ} {T : Bands m S}

omit [∀ k, Fintype (S k)] in
theorem relax_bands (ht : BandsClose m F G T κ) (h : κ ≤ κ') :
    BandsClose m F G T κ' := by
  intro e j
  obtain ⟨hf,hg,h₁,h₂⟩ := ht e j
  exact ⟨hf,hg,h₁.trans h,h₂.trans h⟩

theorem restrict_inverse (hi : BandEstimate m I A F G a α κ C) (h : κ' ≤ κ) :
    BandEstimate m I A F G a α κ' C := by
  intro w hw W _ T g d r N ht hg hd hr hc
  exact hi w hw W T g d r N ht hg hd hr (fun t => relax_bands (hc t) h)

end Inverse

/-- C is the norm of the inverse, D the accuracy of the previous
stage, A the constant in the energy estimate and V the drift bound. -/
structure TrialBudget (a μ L ρ C D A V H B J ν : ℝ) : Prop where
  one : 1 ≤ H
  lipschitz : L ≤ H-1
  nonneg : 0 ≤ B
  source : D + 1 ≤ B
  parameter : H * (energyCap a A μ + 1) ≤ B
  drift : Real.exp (μ/4)*L*V ≤ B
  first : 2*(L*(energyCap a A μ + 1)) ≤ budget H B
  ends : 2*D+2*L*Bootstrap.allowance L 1 ≤ budget H B
  equality : J = activeRadius C H B
  positive : 0 < J
  inside : 0 < ν
  room : ν ≤ scalarReserve ρ H L J
  upper : ν ≤ 1

variable {a μ L ρ C D A V H B J ν : ℝ}

theorem trial_budget (hρ : 0 < ρ) (hC : 0 < C) (hL : 0 ≤ L) (hH : L ≤ H-1)
    (a μ D A V : ℝ) :
    ∀ᶠ B : ℝ in atTop,
      let J := activeRadius C H B
      0 < scalarReserve ρ H L J ∧ ∀ ν, 0 < ν → ν ≤ scalarReserve ρ H L J → ν ≤ 1 → TrialBudget a μ L ρ C D A V H B J ν := by
  have ho : 1 ≤ H := by linarith
  let s := energyCap a A μ + 1
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (D+1),
    eventually_ge_atTop (H*s),eventually_ge_atTop (Real.exp (μ/4)*L*V),
    eventually_ge_atTop (2*(L*s)),eventually_ge_atTop (2*D+2*L*Bootstrap.allowance L 1)]
      with B hB hD hs hV hf he
  intro J
  refine ⟨scalarReserve_pos hρ ho hL (activeRadius_pos hC ho hB),?_⟩
  intro ν hν hr hu
  have hb : B ≤ budget H B := by
    unfold budget
    nlinarith only [hB,ho,mul_nonneg (zero_le_one.trans ho) hB]
  exact ⟨ho,hH,hB,hD,hs,hV,hf.trans hb,he.trans hb,rfl,activeRadius_pos hC ho hB,hν,hr,hu⟩

end Kirchhoff.Unified.Stage
