module

public import Damping.SpectralEvolution
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Recovering the displacement on a high-frequency window

The first component of the controlled pair is frequency times
displacement. Division takes place only on the selected positive
windows. The complement of their union remains the zero trajectory.
-/

noncomputable section
namespace Damping.Clusters.Windows
open MeasureTheory Filter Set
open scoped Topology

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} (S : Windows ι U ω)

def unweight (f : S.Profile) : S.Profile := S.weighted (-(1/2)) f

theorem unweight_apply (f : S.Profile) (i : ι) (z : ↥(S.cell i)) :
    S.unweight f i z = f i z / z.val := by
  change z.val ^ (2 * (-(1/2) : ℝ)) * f i z = f i z / z.val
  rw [show 2 * (-(1/2) : ℝ) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]

theorem unweight_bound (f : S.Profile) (i : ι) :
    ‖S.unweight f i‖ ≤ ‖f i‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z => ?_
  rw [unweight_apply, norm_div, Real.norm_of_nonneg (S.freq_pos z).le]
  exact (div_le_self (norm_nonneg _) ((S.positive i).trans z.property.1)).trans
    ((f i).norm_coe_le_norm z)

theorem weighted_half_apply (f : S.Profile) (i : ι) (z : ↥(S.cell i)) :
    S.weighted (1/2) f i z = z.val * f i z := by
  change z.val ^ (2 * (1/2 : ℝ)) * f i z = _
  rw [show (2:ℝ) * (1/2) = 1 by norm_num, Real.rpow_one]

@[simp] theorem weighted_half_unweight (f : S.Profile) :
    S.weighted (1/2) (S.unweight f) = f := by
  funext i
  apply ContinuousMap.ext
  intro z
  rw [weighted_half_apply, unweight_apply, mul_div_cancel₀ _ (S.freq_pos z).ne']

@[simp] theorem powerTotal_half_unweight (f : S.Profile) :
    S.powerTotal (1/2) (S.unweight f) = S.total f := by
  rw [powerTotal, weighted_half_unweight]

/-- Pointwise first-order equation in the weighted variables. -/
def PairMotion (J : Set ℝ) (γ c : ℝ → ℝ) (x v : ℝ → S.Profile) : Prop :=
  ∀ i, ∀ z : ↥(S.cell i), ∀ t ∈ J, HasDerivWithinAt
    (fun s => (x s i z, v s i z))
    (z.val * v t i z, -z.val * c t * x t i z - 2 * γ z * v t i z) J t

variable {S} {x v : ℝ → S.Profile} {J : Set ℝ} {γ c : ℝ → ℝ}

theorem Rapid.unweight (hx : S.Rapid J x) :
    S.Rapid J (fun t => S.unweight (x t)) := by
  refine ⟨fun i => continuousOn_const.mul (hx.cont i), ?_⟩
  intro q hq t ht
  obtain ⟨b,hb,he⟩ := hx.bound q hq t ht
  refine ⟨b,hb,?_⟩
  filter_upwards [he] with s hs i
  exact (mul_le_mul_of_nonneg_left (S.unweight_bound _ _)
    (Real.rpow_nonneg (zero_le_one.trans ((S.positive i).trans (S.ordered i))) _)).trans (hs i)

theorem PairMotion.solves (h : S.PairMotion J γ c x v) :
    S.Solves J γ c (fun t => S.unweight (x t)) v := by
  intro i z
  have hn := (S.freq_pos z).ne'
  refine ⟨rfl,rfl,fun t ht => ?_,fun t ht => ?_⟩
  · simp only [unweight_apply]
    have hx : HasDerivWithinAt (fun s => x s i z) (z.val * v t i z) J t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h i z t ht)
    exact (hx.div_const z.val).congr_deriv (mul_div_cancel_left₀ _ hn)
  · have hv : HasDerivWithinAt (fun s => v s i z)
        (-z.val * c t * x t i z - 2 * γ z * v t i z) J t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h i z t ht)
    refine hv.congr_deriv ?_
    simp only [smul_eq_mul, unweight_apply, mul_div_cancel₀ _ hn, neg_mul]

theorem PairMotion.kirchhoff {m : ℝ → ℝ} (h : S.PairMotion J γ c x v)
    (hc : EqOn c (fun t => m (‖S.total (x t)‖^2)) J) :
    S.Solves J γ (fun t => m (‖S.powerTotal (1/2) (S.unweight (x t))‖^2))
      (fun t => S.unweight (x t)) v := by
  have hh : S.PairMotion J γ (fun t => m (‖S.total (x t)‖^2)) x v := by
    intro i z t ht
    rw [← hc ht]
    exact h i z t ht
  simpa only [powerTotal_half_unweight] using hh.solves

variable [Countable ι] [CompleteSpace H]

theorem Rapid.strain_unweight (hx : S.Rapid J x) {t : ℝ} (ht : t ∈ J) :
    Local.strain ν ω (S.coord (S.unweight (x t))) = ‖S.total (x t)‖^2 := by
  simpa only [powerTotal_half_unweight] using hx.unweight.strain ht

theorem PairMotion.evolution {m : ℝ → ℝ} (h : S.PairMotion J γ c x v)
    (h0 : 0 ∈ J) (hJ : J.OrdConnected) (hw : ∀ y, 0 ≤ ω y)
    (hx : S.Rapid J x) (hv : S.Rapid J v)
    (hc : EqOn c (fun t => m (‖S.total (x t)‖^2)) J) :
    Spectral.Evolution U ω (γ ∘ ω) m J (S.total (S.unweight (x 0))) (S.total (v 0))
      (fun t => S.total (S.unweight (x t))) (fun t => S.total (v t)) :=
  (h.kirchhoff hc).evolution h0 hJ hw hx.unweight hv (fun _ _ => rfl)

end Damping.Clusters.Windows
