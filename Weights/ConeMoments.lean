module

public import Weights.ConeMeasure
public import Weights.ConeSlope

/-!
# Averaging the one-dimensional inequalities

For each increase in the radial exponent there is one additional
coordinate derivative. The constants depend only on the chosen family
of directions, with no dependence on the distance to the boundary.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.Cone.Rays

open Set MeasureTheory Filter
open scoped ContDiff Topology

variable {d : ℕ} {x : Space d} {D Ω U : Set (Space d)} {f : Space d → ℝ} {K : ℝ}

private def single (x : Space d) (k : ℕ) (f : Space d → ℝ) (v : Space d) : ℝ :=
  ∫ s in Icc (0:ℝ) 1, s ^ k * f (x + s • v) ^ 2

private def gradient (x : Space d) (k : ℕ) (f : Space d → ℝ) (v : Space d) : ℝ :=
  ∑ i, single x k (partialD i f) v

private theorem grad_integral (h : Rays x D Ω U) (ho : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (k : ℕ) :
    IntegrableOn (gradient x k f) D ∧
    (∫ v in D, gradient x k f v) = ∑ i, moment x D k (partialD i f) := by
  have hh : ∀ i ∈ Finset.univ, Integrable (single x k (partialD i f)) (volume.restrict D) :=
    fun i _ => (h.integrable (BoundaryJet.partialD_smooth ho hf i).continuousOn k).integral_prod_left
  exact ⟨integrable_finsetSum _ hh,integral_finsetSum _ hh⟩

theorem start (h : Rays x D Ω U) (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hK : ∀ v ∈ D, ‖v‖ ^ 2 ≤ K) :
    volume.real D * f x ^ 2 ≤
    2 * moment x D 0 f + K * ∑ i, moment x D 0 (partialD i f) := by
  obtain ⟨hg,hg'⟩ := h.grad_integral ho hf 0
  have hi : IntegrableOn (single x 0 f) D :=
    (h.integrable hf.continuousOn 0).integral_prod_left
  calc
    _ = ∫ _ in D, f x ^ 2 := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ v in D, 2 * single x 0 f v + K * gradient x 0 f v := by
      refine setIntegral_mono_on (integrableOn_const h.compact.measure_lt_top.ne)
        ((hi.const_mul (2:ℝ)).add (hg.const_mul K)) h.compact.measurableSet ?_
      intro v hv
      have hm : ∀ s ∈ Icc (0:ℝ) 1, x + s • v ∈ Ω := fun _ hs => h.mem hv hs
      obtain ⟨hd,hc⟩ := slope ho hf hm
      have ha := ray_start hd hc
      simp only [zero_smul,add_zero] at ha
      have hb := slope_moment_le ho hf hm (hK v hv) 0
      unfold single gradient
      simp only [single,pow_zero,one_mul] at hb ⊢
      exact ha.trans (add_le_add_right hb _)
    _ = _ := by
      rw [integral_add (hi.const_mul (2:ℝ)) (hg.const_mul K),integral_const_mul,
        integral_const_mul,hg']
      rfl

theorem step (h : Rays x D Ω U) (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hK : ∀ v ∈ D, ‖v‖ ^ 2 ≤ K) {a : H U} (ha : f =ᵐ[μ U] a) (k : ℕ) :
    moment x D k f ≤
    2 * ‖a‖ ^ 2 + 4 * (K * ∑ i, moment x D (k+1) (partialD i f)) := by
  obtain ⟨hg,hg'⟩ := h.grad_integral ho hf (k+1)
  have hi : IntegrableOn (single x k f) D :=
    (h.integrable hf.continuousOn k).integral_prod_left
  have he : IntegrableOn (fun v => f (x+v) ^ 2) D := by
    have hm : MapsTo (fun v => x + v) D Ω := by
      intro v hv
      simpa only [one_smul] using h.mem hv (s := 1) ⟨zero_le_one,le_rfl⟩
    exact ((hf.continuousOn.comp (continuous_const.add continuous_id).continuousOn hm).pow 2)
      |>.integrableOn_compact h.compact
  calc
    moment x D k f ≤ ∫ v in D, 2 * f (x+v) ^ 2 + 4 * (K * gradient x (k+1) f v) := by
      refine setIntegral_mono_on hi
        ((he.const_mul (2:ℝ)).add ((hg.const_mul K).const_mul (4:ℝ))) h.compact.measurableSet ?_
      intro v hv
      have hm : ∀ s ∈ Icc (0:ℝ) 1, x + s • v ∈ Ω := fun _ hs => h.mem hv hs
      obtain ⟨hd,hc⟩ := slope ho hf hm
      have hh := ray_step hd hc k
      simp only [one_smul] at hh
      exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (slope_moment_le ho hf hm (hK v hv) (k+1)) (by norm_num)))
    _ ≤ _ := by
      rw [integral_add (he.const_mul (2:ℝ)) ((hg.const_mul K).const_mul (4:ℝ)),
        integral_const_mul,integral_const_mul,integral_const_mul,hg']
      exact add_le_add (mul_le_mul_of_nonneg_left (h.last ha) (by norm_num)) le_rfl

end Kirchhoff.Weights.Domains.Cone.Rays
