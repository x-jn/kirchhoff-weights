module

public import Unified.BootstrapMoments
public import Unified.StageEnergyBox

@[expose] public section

/-!
# The cumulative energy and the distance to the nominal parameters

The same initial total energy is used for every reading of a node.
The upper bound on dissipation is summed only once per chronological
step. The two passive masses are estimated independently of the length
of the path.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Damping.Arcs Damping.Extension Damping.Waits Finset Filter
open Weights.Inverse (Energy)

variable {ι : Type*} {I B : Finset ι}
    {β Z T E F η t r H : ℝ} {W ρ d : ι → ℝ} {x v : ι → ℝ → ℝ}
    {a R α : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ}
    {W₀ N n : ℕ} {losses : ℕ → ℝ}

/-- The cost and drift estimates used on an edge follow from the same
bounded arc, including when the damping is zero. -/
theorem local_cost (h : Bounded I β H T r W ρ d x v)
    (hB : B ⊆ I) (hρ : ∀ i ∈ B, |ρ i| ≤ H*r*W i) (ht : t ∈ Set.Icc 0 T) :
    (0 ≤ loss I d v 0 t ∧ loss I d v 0 t ≤ (4*ceiling H*T)*r) ∧
    dist (parameter I B β x v 0) (parameter I B β x v t) ≤
      r*((H^2 + driftFactor H)*T) := by
  refine ⟨h.loss_le ht,?_⟩
  rw [dist_comm,dist_eq_norm,mul_comm r]
  exact h.parameter_drift hB hρ ht

theorem cumulative (h : Schedule a R U S₀ H₀) (hp : Allowed S₀ H₀ W₀ p)
    (hF : 0 ≤ F)
    (hcost : ∀ k < n, 0 ≤ losses k ∧ losses k ≤ F * radius a R U S₀ H₀ p k) (E : ℝ) :
    0 ≤ E-update E losses n ∧ E-update E losses n ≤ F * (count W₀ * total a R U H₀) := by
  rw [update,sub_sub_cancel]
  refine ⟨sum_nonneg fun i hi => (hcost _ (mem_range.mp hi)).1,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_radius hp n) hF)
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => (hcost _ (mem_range.mp hi)).2

theorem cumulative_fin (h : Schedule a R U S₀ H₀) (hp : Allowed S₀ H₀ W₀ p)
    (hF : 0 ≤ F) {Y : Energy N} (h₀ : Y 0 = E)
    (hstep : ∀ i : Fin N, Y i.succ = Y i.castSucc - losses i.val)
    (hcost : ∀ k < N, 0 ≤ losses k ∧ losses k ≤ F * radius a R U S₀ H₀ p k)
    (i : Fin (N+1)) :
    0 ≤ E-Y i ∧ E-Y i ≤ F * (count W₀ * total a R U H₀) := by
  rw [energyUpdate_unique h₀ hstep]
  exact cumulative h hp hF (n := i.val)
    (fun k hk => hcost k (hk.trans_le (Nat.le_of_lt_succ i.isLt))) E

def closeToBase (ι : Type*) (a R α β E F η : ℝ) (U S₀ H₀ : ℕ → ℝ) (W₀ : ℕ) : Prop :=
  ∀ (p : ℕ → ℕ), Allowed S₀ H₀ W₀ p →
  ∀ (n : ℕ) (losses : ℕ → ℝ),
    (∀ k < n, 0 ≤ losses k ∧ losses k ≤ F * radius a R U S₀ H₀ p k) →
    ∀ (I B : Finset ι) (l : ι → ℕ) (x v : ι → ℝ → ℝ) (t : ℝ),
      PassiveSmall B l α S₀ x v t → energy I β x v t = update E losses n →
      stiffness B β x t ≤ β+1 ∧ dist (parameter I B β x v t) (β,E) ≤ η

/-- The two passive masses and the cumulative loss are small uniformly
on the chronological prefix, even at the last node. -/
theorem parameters_close (ι : Type*) {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hβ : 0 ≤ β) (E : ℝ)
    (hF : 0 ≤ F) (hη : 0 < η) (W₀ : ℕ) :
    ∀ᶠ R : ℝ in atTop, closeToBase ι a R α β E F η (𝒰 R) (𝒮 R) (ℋ R) W₀ := by
  have hhalf : 0 < η/2 := by positivity
  have hZ : 0 < 1+(β+1) := by positivity
  have hlim := (h.total_tendsto.const_mul (count W₀)).const_mul F
  rw [mul_zero,mul_zero] at hlim
  have hs := moments (ι := ι) h hα 0
    (show 0 < min 1 (η / 2 / (1+(β+1))) by positivity)
  filter_upwards [h.schedules,hlim.eventually_le_const hhalf,hs] with R hr hl hm
  intro p hp n losses hcost I B l x v t hpass henergy
  have hb := hm B l x v t hpass
  obtain ⟨hu,hv⟩ := mass_le_zero_moment B l a R x v t
  have hz : stiffness B β x t ≤ β+1 := add_le_add le_rfl
    (hu.trans (hb.trans (min_le_left ..)))
  have he := cumulative hr hp hF hcost E
  have he' : |energy I β x v t-E| ≤ η/2 := by
    rw [henergy,abs_sub_comm,abs_of_nonneg he.1]
    exact he.2.trans hl
  refine ⟨hz,(parameter_nominal hβ hz
    (hu.trans (hb.trans (min_le_right ..))) (hv.trans (hb.trans (min_le_right ..))) E).trans ?_⟩
  rw [mul_div_cancel₀ _ hZ.ne']
  linarith only [he']

end Kirchhoff.Unified.Stage.Bootstrap
