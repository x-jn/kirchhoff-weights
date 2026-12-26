module

public import Damping.GlueMaximal

@[expose] public section

/-!
# The endpoint criterion for an arbitrary spectral trajectory

Finite variation gives an actual graph trace and a continuation of the
original representative. Infinite variation forces divergence of the
differentiated graph density along the full left filter.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Damping.Local.IsSolution

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u₀ v₀ : Y → E} {u v U V : ℝ → Y → E} {b T : ℝ}

/-- Even a competing solution reaching T, without any prescribed choice of
representative, forces finiteness of the strain variation on the old interval. -/
theorem finite_variation_of_reachable
    (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hU : IsSolution ν ω g m (Icc 0 b) 0 u₀ v₀ U V) (hb : T ≤ b)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hLaw : KirchhoffLaw m) :
    (∫⁻ z in Ico 0 T, ENNReal.ofReal
      |derivWithin (fun t => strain ν ω (u t)) (Ico 0 T) z|) < ⊤ := by
  rw [hs.variation_eq_lintegral hmω hω, ← hs.finite_variation_iff hmω hω]
  obtain ⟨hm, μ, hμ, hmμ⟩ := hLaw
  have hsub : Ico 0 T ⊆ Icc 0 b := fun _ ht => ⟨ht.1, ht.2.le.trans hb⟩
  have hint := (hU.continuousOn_strainRate hω hmω).abs.integrableOn_Icc (μ := volume)
  refine (hint.mono_set hsub).congr_fun ?_ measurableSet_Ico
  intro t ht
  have heq : strainRate ν ω (U t) (V t) = strainRate ν ω (u t) (v t) := by
    apply integral_congr_ae
    filter_upwards [hU.unique hs hmω hω hg hm hμ hmμ ordConnected_Icc ordConnected_Ico]
      with y hy
    obtain ⟨hx, hv⟩ := hy t ⟨hsub ht, ht⟩ ht.1
    rw [hx, hv]
  exact congrArg abs heq

variable [CompleteSpace E]

/-- A singularity of the strain variation and a full left blow-up
of the differentiated graph density give the same obstruction. -/
theorem infinite_variation_iff_density_tendsto
    (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hD : InDomain ν ω u₀ v₀) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hmg : Measurable g) (hg : ∀ y, 0 ≤ g y) (hLaw : KirchhoffLaw m) :
    (∫⁻ z in Ico 0 T, ENNReal.ofReal
      |derivWithin (fun t => strain ν ω (u t)) (Ico 0 T) z|) = ⊤ ↔
    Tendsto (fun t => ∫ y, density (ω y) (u t y) (v t y) ∂ν) (𝓝[<] T) atTop := by
  obtain ⟨hm, μ, hμ, hmμ⟩ := hLaw
  constructor
  · intro hinf
    apply (uniformLocal ν E hmω hmg hω hg hm hμ hmμ).tendsto_density hs.start.2 hs
    rintro b ⟨U, V, hU⟩
    exact lt_of_not_ge fun hb =>
      (hs.finite_variation_of_reachable hU hb hmω hω hg ⟨hm, μ, hμ, hmμ⟩).ne hinf
  · intro hdiv
    rw [hs.variation_eq_lintegral hmω hω]
    have hvar := hs.variation_tendsto_of_density_tendsto hD hω hg hm hμ hmμ
      (hs.continuousOn_strainRate hω hmω)
      (fun _ ht => hs.hasDerivWithinAt_strain ordConnected_Ico hω hmω ht) hdiv
    by_contra h
    exact not_integrableOn_of_variation_tendsto hs.start.2 hvar
      ((hs.finite_variation_iff hmω hω).mpr (lt_top_iff_ne_top.mpr h))

/-- On a trajectory of finite variation the endpoint values of its
extension are the strong graph trace. The integral giving the squared
distance is finite at every time in the original interval. -/
theorem graph_limit_of_finite_variation
    (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hD : InDomain ν ω u₀ v₀) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hmg : Measurable g) (hg : ∀ y, 0 ≤ g y) (hLaw : KirchhoffLaw m)
    (hfinite : (∫⁻ z in Ico 0 T, ENNReal.ofReal
      |derivWithin (fun t => strain ν ω (u t)) (Ico 0 T) z|) < ⊤) :
    ∃ p q, InDomain ν ω p q ∧
      (∀ t ∈ Ico 0 T, Integrable (fun y => ‖u t y - p y‖ ^ 2 +
        density (ω y) (u t y - p y) (v t y - q y)) ν) ∧
      Tendsto (fun t => ∫ y, (‖u t y - p y‖ ^ 2 +
        density (ω y) (u t y - p y) (v t y - q y)) ∂ν) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨b, hb, U, V, hU, heq⟩ :=
    (hs.extend_iff_finite_variation hD hmω hω hmg hg hLaw).mpr hfinite
  have hT : T ∈ Icc 0 b := ⟨hs.start.2.le, hb.le⟩
  have hdom := hU.domain T hT
  refine ⟨U T, V T, hdom, fun t ht =>
    Regularity.integrable_graph_diff (hs.domain t ht) hdom hω hmω, ?_⟩
  have hmem : Icc 0 b ∈ 𝓝[<] T :=
    mem_of_superset (Ioo_mem_nhdsLT hs.start.2) fun _ ht =>
      ⟨ht.1.le, ht.2.le.trans hb.le⟩
  apply ((hU.cont T hT).mono_left (nhdsWithin_le_of_mem hmem)).congr'
  filter_upwards [Ico_mem_nhdsLT hs.start.2] with t ht
  rw [(heq t ht).1, (heq t ht).2]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem split_sq (p q : E) :
    ‖p‖ ^ 2 ≤ 2 * (‖p - q‖ ^ 2 + ‖q‖ ^ 2) := by
  have h := norm_add_le (p - q) q
  rw [sub_add_cancel] at h
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖p - q‖ - ‖q‖)]

omit [CompleteSpace E] in
private theorem split_density {r : ℝ} (hr : 0 ≤ r) (u v p q : E) :
    density r u v ≤ 2 * ((‖u - p‖ ^ 2 + density r (u - p) (v - q)) + density r p q) := by
  unfold density
  rw [smul_sub]
  have h : ‖r • u‖ ^ 2 + ‖v‖ ^ 2 ≤
      2 * ((‖r • u - r • p‖ ^ 2 + ‖v - q‖ ^ 2) + (‖r • p‖ ^ 2 + ‖q‖ ^ 2)) := by
    linarith only [split_sq (r • u) (r • p), split_sq v q]
  linarith only [mul_le_mul_of_nonneg_left h (add_nonneg zero_le_one hr), sq_nonneg ‖u - p‖]

/-- Conversely, a graph trace already rules out a maximal finite endpoint. -/
theorem finite_variation_of_graph_limit
    (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hD : InDomain ν ω u₀ v₀) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hmg : Measurable g) (hg : ∀ y, 0 ≤ g y) (hLaw : KirchhoffLaw m)
    {p q : Y → E} (hpq : InDomain ν ω p q)
    (hlim : Tendsto (fun t => ∫ y, (‖u t y - p y‖ ^ 2 +
        density (ω y) (u t y - p y) (v t y - q y)) ∂ν) (𝓝[<] T) (𝓝 0)) :
    (∫⁻ z in Ico 0 T, ENNReal.ofReal
      |derivWithin (fun t => strain ν ω (u t)) (Ico 0 T) z|) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro hinf
  have hdiv := (hs.infinite_variation_iff_density_tendsto hD hmω hω hmg hg hLaw).mp hinf
  let B := ∫ y, density (ω y) (p y) (q y) ∂ν
  have hnear := hlim.eventually (gt_mem_nhds zero_lt_one)
  have hI : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hs.start.2
  obtain ⟨t, ht, ht₁, ht₂⟩ :=
    (hI.and (hnear.and (hdiv.eventually (eventually_gt_atTop (2 * (1 + B)))))).exists
  have hi := Regularity.integrable_graph_diff (hs.domain t ht) hpq hω hmω
  have h := integral_mono (hs.domain t ht).weighted ((hi.add hpq.weighted).const_mul 2)
    (fun y => split_density (hω y) (u t y) (v t y) (p y) (q y))
  rw [integral_const_mul, integral_add' hi hpq.weighted] at h
  exact ht₂.not_ge (h.trans
    (mul_le_mul_of_nonneg_left (add_le_add ht₁.le le_rfl) (by positivity)))

end Damping.Local.IsSolution
