module

public import Kirchhoff.PDE.Topology
public import Kirchhoff.PDE.Uniqueness

@[expose] public section

/-!
# The energy path and the maximal time of smooth existence

Parseval's identity applied to two time slices identifies their energy-space
distance with spatial integrals of differences of continuous derivatives.
Consequently any classical trajectory passing through an interior time has a
strong trace there. This obstruction to continuation is independent of uniqueness.
-/

noncomputable section
namespace Kirchhoff

open Set Filter MeasureTheory Real
open scoped Topology ContDiff

private theorem coeff_sub_continuous {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 π))
    (hg : ContinuousOn g (Icc 0 π)) (n : ℕ) :
    coeff (f - g) n = coeff f n - coeff g n := by
  have hi := (Dirichlet.memLp_of_continuousOn hf).integrable_mul (memLp_sine n)
  have hj := (Dirichlet.memLp_of_continuousOn hg).integrable_mul (memLp_sine n)
  unfold coeff
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub hi hj

private theorem hasSum_gradient {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 π))
    (h₀ : f 0 = 0) (hπ : f π = 0) :
    HasSum (fun n => (freq n * coeff f n) ^ 2) (strain f) := by
  rw [strain_eq_integral_mul_laplacian hf h₀ hπ]
  refine (hasSum_coeff_mul_coeff (Dirichlet.memLp_of_continuousOn hf.continuousOn)
    (memLp_laplacian hf)).congr_fun fun n => ?_
  rw [coeff_laplacian hf h₀ hπ n]
  ring

variable {u w : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {T S t s : ℝ}

private theorem spatial_error_tendsto_zero
    (hc : ContinuousOn (Function.uncurry u) (Strip.rect T)) (hs : s ∈ Ico 0 T) :
    Tendsto (fun t => ∫ x in Ioo 0 π, (u t x - u s x) ^ 2) (𝓝[Ico 0 T] s) (𝓝 0) := by
  have hfixed : ContinuousOn (fun z : ℝ × ℝ => u s z.2) (Strip.rect T) :=
    (continuousOn_spaceSlice hc hs).comp continuousOn_snd fun _ hz => hz.2
  have h := continuousOn_spaceIntegral (u := fun t x => (u t x - u s x) ^ 2)
    ((hc.fun_sub hfixed).fun_pow 2)
  simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, integral_zero] using (h s hs).tendsto

namespace SmoothSolution

theorem spatial_C2 (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    ContDiffOn ℝ 2 (u t) (Icc 0 π) := by
  have h : ContDiffOn ℝ ∞ (u t) (Icc 0 π) :=
    hu.smooth.comp (f := fun x => (t, x)) (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨ht, hx⟩)
  exact h.of_le (by simp)

/-- The strong energy path is defined for every classical solution. -/
theorem energy_domains (hu : SmoothSolution u T u₀ u₁) (t : ℝ) (ht : t ∈ Ico 0 T) :
    InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t) := by
  have hf := hu.spatial_C2 ht
  have hg := Dirichlet.memLp_of_continuousOn (continuousOn_spaceSlice hu.continuousOn_velocity ht)
  refine ⟨⟨Dirichlet.memLp_of_continuousOn hf.continuousOn, ?_⟩, ⟨hg, ?_⟩⟩
  · simpa only [mode_half] using
      (hasSum_gradient hf (hu.boundary t ht).1 (hu.boundary t ht).2).summable
  · simpa only [mode_zero] using summable_sq_coeff hg

/-- Parseval for differences of two time slices, with representatives continuous
on the full closed string used for their spatial derivatives. -/
theorem hasSum_energyDiff (hu : SmoothSolution u T u₀ u₁)
    (ht : t ∈ Ico 0 T) (hs : s ∈ Ico 0 T) :
    HasSum (energyDiff u t (fun n => freq n * coeff (u s) n) (coeff (velocity u s)))
      ((∫ x in Ioo 0 π, (Strip.dx T u t x - Strip.dx T u s x) ^ 2) +
       (∫ x in Ioo 0 π, (velocity u t x - velocity u s x) ^ 2)) := by
  have ht' := hu.spatial_C2 ht
  have hs' := hu.spatial_C2 hs
  have hgrad := hasSum_gradient (f := u t - u s) (ht'.sub hs')
    (by simp [(hu.boundary t ht).1, (hu.boundary s hs).1])
    (by simp [(hu.boundary t ht).2, (hu.boundary s hs).2])
  have hstrain : strain (u t - u s) =
      ∫ x in Ioo 0 π, (Strip.dx T u t x - Strip.dx T u s x) ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    exact congrArg (fun r : ℝ => r ^ 2)
      ((Strip.hasDerivAt_space hu.smooth ht hx).sub (Strip.hasDerivAt_space hu.smooth hs hx)).deriv
  rw [hstrain] at hgrad
  have hvt := continuousOn_spaceSlice hu.continuousOn_velocity ht
  have hvs := continuousOn_spaceSlice hu.continuousOn_velocity hs
  have hvel := hasSum_sq_coeff (Dirichlet.memLp_of_continuousOn (hvt.sub hvs))
  refine (hgrad.add hvel).congr_fun fun n => ?_
  rw [coeff_sub_continuous ht'.continuousOn hs'.continuousOn, coeff_sub_continuous hvt hvs,
    mul_sub, energyDiff]

/-- Every classical trajectory is strongly continuous in the energy coordinates. -/
theorem continuousOn_energyPath (hu : SmoothSolution u T u₀ u₁) :
    ContinuousOn (energyPath u T hu.energy_domains) (Ico 0 T) := by
  intro s hs
  rw [ContinuousWithinAt, energyPath_tendsto_iff hu.energy_domains self_mem_nhdsWithin]
  have hx := spatial_error_tendsto_zero (u := Strip.dx T u)
    (Strip.smooth_diff hu.smooth (0, 1)).continuousOn hs
  have hv := spatial_error_tendsto_zero hu.continuousOn_velocity hs
  have h := hx.add hv
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ha : ⇑(energyPath u T hu.energy_domains s).1 = fun n => freq n * coeff (u s) n :=
    funext (energyPath_fst hu.energy_domains hs)
  have hb : ⇑(energyPath u T hu.energy_domains s).2 = coeff (velocity u s) :=
    funext (energyPath_snd hu.energy_domains hs)
  rw [ha, hb]
  exact (hu.hasSum_energyDiff ht hs).tsum_eq.symm

/-- Equivalently, the trajectory is continuous for the product of the graph
topology on the half-power domain and the norm topology on L². -/
theorem continuousOn_physicalPath (hu : SmoothSolution u T u₀ u₁) :
    ContinuousOn (Dirichlet.physicalPath u T hu.energy_domains) (Ico 0 T) := by
  intro s hs
  rw [ContinuousWithinAt, Dirichlet.coordinates.isInducing.tendsto_nhds_iff,
    Dirichlet.coordinates_physicalPath hu.energy_domains]
  have he := congrFun (Dirichlet.coordinates_physicalPath hu.energy_domains) s
  rw [Function.comp_apply] at he
  rw [he]
  exact hu.continuousOn_energyPath s hs

/-- Both components of the energy state agree on the common interval. -/
theorem unique_velocity (hu : SmoothSolution u T u₀ u₁) (hw : SmoothSolution w S u₀ u₁)
    (ht : t ∈ Ico 0 T) (ht' : t ∈ Ico 0 S) {x : ℝ} (hx : x ∈ Icc 0 π) :
    velocity u t x = velocity w t x := by
  have he : (fun r => u r x) =ᶠ[𝓝[Ici 0] t] fun r => w r x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht'.2)] with r hr hrT hrS
    exact hu.unique hw ⟨hr, hrT⟩ ⟨hr, hrS⟩ hx
  exact he.derivWithin_eq_of_mem ht.1

variable {w₀ w₁ : ℝ → ℝ}

private theorem coeff_eq_of_eqOn {f g : ℝ → ℝ} (he : EqOn f g (Ioo 0 π)) (n : ℕ) :
    coeff f n = coeff g n :=
  setIntegral_congr_fun measurableSet_Ioo fun _ hx => congrArg (· * _) (he hx)

private theorem path_eq (hu : SmoothSolution u T u₀ u₁) (hw : SmoothSolution w S w₀ w₁)
    (ht : t ∈ Ico 0 T) (ht' : t ∈ Ico 0 S) (he : EqOn (u t) (w t) (Ioo 0 π))
    (hv : EqOn (velocity u t) (velocity w t) (Ioo 0 π)) :
    energyPath u T hu.energy_domains t = energyPath w S hw.energy_domains t := by
  refine Prod.ext (lp.ext (funext fun n => ?_)) (lp.ext (funext fun n => ?_))
  · rw [energyPath_fst hu.energy_domains ht, energyPath_fst hw.energy_domains ht',
      coeff_eq_of_eqOn he]
  · rw [energyPath_snd hu.energy_domains ht, energyPath_snd hw.energy_domains ht',
      coeff_eq_of_eqOn hv]

/-- No classical continuation can agree with the displacement on a left
neighborhood of the terminal time, even if its initial data are left arbitrary.
The velocity agrees there by local differentiation. -/
theorem no_later_of_eventualEq (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (htr : NoStrongTrace u T) (hw : SmoothSolution w S w₀ w₁)
    (he : ∀ᶠ t in 𝓝[<] T, EqOn (u t) (w t) (Ioo 0 π)) : S ≤ T := by
  by_contra! hTS
  have hm := Ico_mem_nhdsLT hT
  have hS : Ico 0 S ∈ 𝓝[<] T := mem_of_superset hm (Ico_subset_Ico_right hTS.le)
  have hc := (hw.continuousOn_energyPath T ⟨hT.le, hTS⟩).tendsto.mono_left
    (nhdsWithin_le_of_mem hS)
  apply (noStrongTrace_iff_lp hT hu.energy_domains).mp htr (energyPath w S hw.energy_domains T)
  apply hc.congr'
  obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  filter_upwards [hm, hS, Ioo_mem_nhdsLT ha] with t ht ht' hat
  refine (hu.path_eq hw ht ht' (hs hat) ?_).symm
  intro x hx
  have hnear : (fun r => u r x) =ᶠ[𝓝[Ici 0] t] fun r => w r x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hat)] with r hr
    exact hs hr hx
  exact hnear.derivWithin_eq_of_mem ht.1

/-- Uniqueness prevents any second smooth solution with the same data from
surviving beyond the singular time. -/
theorem maximal (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (htr : NoStrongTrace u T) (hw : SmoothSolution w S u₀ u₁) : S ≤ T := by
  by_contra! hTS
  apply not_le_of_gt hTS
  apply hu.no_later_of_eventualEq hT htr hw
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  exact fun _ hx => hu.unique hw ht (Ico_subset_Ico_right hTS.le ht) (Ioo_subset_Icc_self hx)

/-- Changing the initial representatives outside the string does not affect
the comparison of lifespans. -/
theorem maximal_of_eqOn (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (htr : NoStrongTrace u T) (hw : SmoothSolution w S w₀ w₁)
    (h₀ : EqOn u₀ w₀ (Icc 0 π)) (h₁ : EqOn u₁ w₁ (Icc 0 π)) : S ≤ T := by
  have hw' : SmoothSolution w S u₀ u₁ := {
    hw with
    initial := fun x hx => ⟨(hw.initial x hx).1.trans (h₀ hx).symm,
      (hw.initial x hx).2.trans (h₁ hx).symm⟩
  }
  exact hu.maximal hT htr hw'

end SmoothSolution

/-- All positive lengths of half-open intervals supporting a classical solution
with the prescribed data. No trace, energy or higher norm assumptions enter. -/
def smoothLifespans (u₀ u₁ : ℝ → ℝ) : Set ℝ :=
  {S | 0 < S ∧ ∃ w, SmoothSolution w S u₀ u₁}

theorem SmoothSolution.isGreatest_lifespan (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (htr : NoStrongTrace u T) : IsGreatest (smoothLifespans u₀ u₁) T := by
  refine ⟨⟨hT, u, hu⟩, ?_⟩
  rintro S ⟨_, w, hw⟩
  exact hu.maximal hT htr hw

/-- The same trajectory that exhibits the two terminal phenomena realizes the
maximal smooth lifespan for its initial data. -/
theorem ClassicalBlowup.maximal (h : ClassicalBlowup) :
    ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      0 < T ∧
      (∀ k : ℕ, InDomain (k : ℝ) u₀ ∧ InDomain (k : ℝ) u₁) ∧
      SmoothSolution u T u₀ u₁ ∧
      (∀ t ∈ Ico 0 T, ∀ s : ℝ, 0 ≤ s → InDomain s (u t) ∧ InDomain s (velocity u t)) ∧
      (∀ t ∈ Ico 0 T, doubledEnergy u t = doubledEnergy u 0) ∧
      NoStrongTrace u T ∧
      (∀ σ : ℝ, 0 < σ →
        Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop) ∧
      IsGreatest (smoothLifespans u₀ u₁) T := by
  obtain ⟨T, u₀, u₁, u, hT, hd, hu, hdom, hE, hn, hdiv⟩ := h
  exact ⟨T, u₀, u₁, u, hT, hd, hu, hdom, hE, hn, hdiv, hu.isGreatest_lifespan hT hn⟩

end Kirchhoff
