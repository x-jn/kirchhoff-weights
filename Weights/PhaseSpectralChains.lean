module

public import Weights.PhaseSpectralPrefix
public import Weights.PhaseSpectralLimit
public import Weights.PhaseSpectralSelect
public import Weights.PhaseScalar

@[expose] public section

/-!
# Operator examples from discrete chains

The shooting assumption concerns only real scalar systems with a fixed
unit displacement allowance. The extension to spectral packets and
the choice of the common scale are consequences.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Damping Damping.Clusters Damping.Spectral
open MeasureTheory Set Filter
open Damping.Waits (ups short long Admissible)
open Damping.Arcs (factor ceiling)
open Unified.Join (envelope)
open Stage.Restore (profileConstant profileConstant_pos)

variable {Y B : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] {A : B →ₗ.[ℝ] B}
    {U : B ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ φ : ℝ → ℝ}
    {p k K : ℕ} [NeZero p] {z : Param p} {a f g lo hi M L β E α μ d T θ ε : ℝ}
    {σ : Type*} {F : Cascade.PassiveRoute.Family σ}

theorem example_of_chains_at
    (hA : IsSelfAdjoint A) (hn : Nonnegative A) (hU : Damping.Spectral.Represents A U ω)
    (hcover : Covered A) (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hE : 0 < E) (hα : 0 < α) (hμ : 0 < μ)
    (hd : 0 < d) (hT : 0 < T) (hM : 1 ≤ M) (hL : 0 < L)
    (hk : 1 ≤ k) (hshift : M ≤ a ^ (k-1)) (had : Admissible γ φ a M θ k)
    (hw : Select.WindowBounds γ φ a f g lo hi M L k) (hz : Chosen F a f g lo hi K z)
    (hb : ScalarConstruction γ φ a M β E α μ d T K k (Ω a f g (factors z)))
    (hε : 0 < ε) : OperatorExample hA hn γ φ ε := by
  let Z := profileConstant a M β E
  let C := factor (ceiling Z) T
  have hZ : 0 < Z := profileConstant_pos hz.grows _ _ _
  have hC : 0 < C := by unfold C factor ceiling; positivity
  have hf := Stage.Family.of_admissible hz.grows had
  have ht := (hf.total_tendsto.const_mul (Stage.count (width K))).const_mul (4 * ceiling Z * T)
  rw [mul_zero,mul_zero] at ht
  have he := ht.div_const (β^2)
  rw [zero_div] at he
  have hpick := select hU hγ hcover hw hz
  obtain ⟨R,hmake,hs,hδ,hcost,hsmall,c,hc,hwin⟩ :=
    (hb.and_eventually (hf.schedules.and
      ((ht.eventually_le_const (half_pos hE)).and ((he.eventually_le_const hε).and
      ((Narrow.envelope_budget hf hα (3*(2*C)) β hE).and hpick))))).exists
  obtain ⟨out,ho,Q,hQ⟩ := hmake c (fun i => (hc i).2.trans (by norm_num))
  let V := ups γ R a M
  let S := short γ R a M
  let H := long γ φ (Damping.Waits.tail γ φ) R a M k
  have hen (i : Label) : 0 < envelope C α S i := mul_pos hC (Stage.cutoff_pos ..)
  obtain ⟨r,hr⟩ := radii β E (horizon a R T V H (width K)) γ c hen
  obtain ⟨N,ha,hN⟩ := hwin r
  have hp := prefixes ha hβ₁ hβ hs ho hd hT hZ.le hμ hr hQ
  refine OperatorExample.mono ?_ hcost
  exact example_of_family hA hn hU hφ hfin hβ hβ₁ hE hδ hM hL hk hshift hα
    (mul_nonneg zero_le_two hC.le) hs hN hsmall hp

end Kirchhoff.Weights.Phase.Atomic
