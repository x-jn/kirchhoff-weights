module

public import Weights.DomainKernelBounds
public import Weights.DomainPatchAverage

/-!
# Bounded averages at common Lebesgue points

The exceptional set is independent of the profile and amplitude. This
allows finite parametrices of arbitrary order at each of the same points.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Patch

open Set Filter Function MeasureTheory
open scoped Topology ContDiff

variable {d : ℕ} {G : Space d → Space d →L[ℝ] Space d}
  {V : Set (Space d)} {a x : Space d} {R : Radial G V a} (P : Patch R)
  {A : Space d × Space d → ℝ} {ν : Measure (Space d)} {ρ : Space d → ℝ}
  {u : ℕ → Lp ℝ 2 ν}

def Good (x : Space d) (u : ℕ → Lp ℝ 2 ν) : Prop :=
  ∀ (i : ℕ) (θ : Shape) (A : Space d × Space d → ℝ), ContDiffOn ℝ ∞ A R.D →
    ∃ M : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), |P.avg A θ (u i) x r| ≤ M

theorem Good.shift {P : Patch R} (h : P.Good x u) : P.Good x (fun j => u (j+1)) :=
  fun i => h (i+1)

theorem Good.tendsto {P : Patch R} (h : P.Good x u) {j : ℕ} (hj : 0 < j)
    (ha : ContDiffOn ℝ ∞ A R.D) (θ : Shape) :
    Tendsto (fun r => r ^ (2*j) * P.avg A θ (u 0) x r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,hM⟩ := h 0 θ A ha
  have ht : Tendsto (fun r : ℝ => |r ^ (2*j)| * M) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => r ^ (2*j)) (𝓝[>] 0) (𝓝 (0 ^ (2*j) : ℝ)) :=
      (continuousAt_id.pow _).continuousWithinAt
    simpa [zero_pow (by omega : 2*j ≠ 0)] using ht.abs.mul_const M
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hM] with r hr
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)

theorem good_ae (ho : IsOpen V) (hc : ContinuousOn ρ V) (hp : ∀ y ∈ V, 0 < ρ y)
    (hν : ν.restrict V = (volume.restrict V).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (u : ℕ → Lp ℝ 2 ν) :
    ∀ᵐ x ∂ν, x ∈ P.U → P.Good x u := by
  filter_upwards [ae_all_iff.mpr fun i : ℕ => ae_kernel_error_tendsto ho hc hp hν (u i)]
    with x he hx i θ A ha
  have hv := P.K_subset (P.U_subset hx)
  obtain ⟨C,B,hC,hB,hK⟩ := P.kernel_estimate ha θ hx
  let K := fun r => P.kernel A θ r x
  have ht := he i hv K C B hC hB hK
  obtain ⟨M,hM⟩ := kernel_mass_eventually_le ho hc hp hν hv K C B hC hB hK
  refine ⟨1 + M * |u i x|, ?_⟩
  filter_upwards [hM, ht.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))]
    with r hm hr
  change |P.avg A θ (u i) x r - (∫ y, K r y ∂ν) * u i x| < 1 at hr
  have h₁ := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hr.le)
  rw [abs_mul] at h₁
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (abs_nonneg _)))

theorem avg_ae_eq (A : Space d × Space d → ℝ) (θ : Shape) (x : Space d) (r : ℝ)
    {v : Lp ℝ 2 ν} {f : Space d → ℝ} (he : (v : Space d → ℝ) =ᵐ[ν] f) :
    P.avg A θ v x r = ∫ y, P.kernel (fun z => A z * f z.2) θ r x y ∂ν := by
  apply integral_congr_ae
  filter_upwards [he] with y hy
  simp only [kernel, truncate, hy]
  ring

theorem good_of_smooth (ho : IsOpen V) (hc : ContinuousOn ρ V) (hp : ∀ y ∈ V, 0 < ρ y)
    (hν : ν.restrict V = (volume.restrict V).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (hu : ∀ i, ∃ f : Space d → ℝ, ContDiff ℝ ∞ f ∧ (u i : Space d → ℝ) =ᵐ[ν] f)
    (hx : x ∈ P.U) : P.Good x u := by
  intro i θ A ha
  obtain ⟨f,hf,he⟩ := hu i
  have h : ContDiffOn ℝ ∞ (fun z => A z * f z.2) R.D :=
    ha.mul (hf.comp contDiff_snd).contDiffOn
  obtain ⟨C,B,hC,hB,hK⟩ := P.kernel_estimate h θ hx
  obtain ⟨M,hM⟩ := kernel_mass_eventually_le ho hc hp hν (P.K_subset (P.U_subset hx))
    (fun r => P.kernel (fun z => A z * f z.2) θ r x) C B hC hB hK
  refine ⟨M, ?_⟩
  filter_upwards [hM] with r hr
  rwa [P.avg_ae_eq A θ x r he]

end Kirchhoff.Weights.Domains.Chart.Patch
