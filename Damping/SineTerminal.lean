module

public import Damping.SineResult
public import Damping.SineRetained
public import Damping.SineMultiplier

@[expose] public section

/-!
# A single physical trajectory through the whole preterminal interval

The two variables of the input system are frequency times displacement
and velocity. The wave, initial data and blow-up time in the conclusion
are fixed before any of the weight or regularity parameters. The loss
identity persists in the scalar terminal limit, while the trajectory in
the energy space has no strongly convergent subsequence.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff
open scoped Topology ContDiff

namespace Damping.String

/-- All clauses refer to the indicated wave and its actual time derivatives. -/
structure PhysicalSingularity (γ φ : ℝ → ℝ) (T c : ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  time_pos : 0 < T
  mass_pos : 0 < c
  data : Weights.AllData φ (w 0) (velocity w 0)
  equation : Classical γ w T (w 0) (velocity w 0)
  domains : ∀ t ∈ Ico 0 T, ∀ q : ℝ, InDomain q (w t) ∧ InDomain q (velocity w t)
  smoothDamping : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => dampedVelocity γ (velocity w p.1) p.2)
    (Ico 0 T ×ˢ Icc 0 Real.pi)
  loss : ∀ t ∈ Ico 0 T,
    Summable (fun n => γ (freq n) * coeff (velocity w t) n ^ 2) ∧
    IntegrableOn (fun x => dampedVelocity (fun z => Real.sqrt (γ z))
      (velocity w t) x ^ 2) (Ioo 0 Real.pi) ∧
    spatialPower γ w t = power γ w t ∧
    HasDerivWithinAt (doubledEnergy w) (-4 * spatialPower γ w t) (Ici 0) t ∧
    IntervalIntegrable (spatialPower γ w) volume 0 t ∧
    doubledEnergy w t + 4 * (∫ s in (0 : ℝ)..t, spatialPower γ w s) = doubledEnergy w 0
  lifetime : IntegrableOn (spatialPower γ w) (Ico 0 T) ∧
    ∃ E ≥ c, 0 < E ∧ Tendsto (doubledEnergy w) (𝓝[<] T) (𝓝 E) ∧
      E + 4 * (∫ s in Ico 0 T, spatialPower γ w s) = doubledEnergy w 0
  escape : Escape.Escapes (𝓝[<] T) (fun t n => freq n * coeff (w t) n)
    (fun t n => coeff (velocity w t) n) c
  noTrace : NoStrongTrace w T
  blowup : ∀ b : ℝ, 0 < b →
    Tendsto (fun t => normSq (1/2 + b) (w t) + normSq b (velocity w t)) (𝓝[<] T) atTop

variable {u v x : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ φ : ℝ → ℝ} {T c G : ℝ} {w : ℝ → ℝ → ℝ}

theorem PhysicalSingularity.energy_domains (h : PhysicalSingularity γ φ T c w)
    (t : ℝ) (ht : t ∈ Ico 0 T) :
    InDomain (1/2) (w t) ∧ InDomain 0 (velocity w t) :=
  ⟨(h.domains t ht _).1, (h.domains t ht _).2⟩

theorem PhysicalSingularity.no_strong_subsequence (h : PhysicalSingularity γ φ T c w)
    {ι : Type*} {f : ι → ℝ} {l : Filter ι} [l.NeBot] (hf : Tendsto f l (𝓝[<] T))
    (p : EnergySeq × EnergySeq) :
    ¬ Tendsto (fun j => energyPath w T h.energy_domains (f j)) l (𝓝 p) :=
  Escape.no_strong_energyPath h.time_pos h.mass_pos h.escape h.energy_domains hf p

theorem PhysicalSingularity.undamped (h : PhysicalSingularity (fun _ => 0) φ T c w) :
    Weights.Breakdown φ := by
  refine ⟨T, w 0, velocity w 0, w, h.time_pos, h.data, h.equation.undamped,
    fun r hr q _ => h.domains r hr q, ?_, h.noTrace, h.blowup⟩
  intro t ht
  simpa [spatialPower, dampedVelocity, sineSeries] using (h.loss t ht).2.2.2.2.2

theorem Solves.singularity (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (hw : AllWeights φ u₀ v₀)
    (hc : 0 < c) (he : Escape.Escapes (𝓝[<] T)
      (fun s n => freq n * positiveModes u s n) (positiveModes v) c) :
    PhysicalSingularity γ φ T c (wave u) := by
  obtain ⟨hi, ⟨E, hec, he0, htend, heq⟩, hne, hbl⟩ := hs.retained ha hb hG hg hγ hc he
  have hwave := hs.classical_of_rapid ha hb hG hg
  have hv : velocity (wave u) 0 = wave v 0 := hs.velocity_eq ha hb hs.2.2.start
  rw [← hs.wave_initial.1, ← hs.wave_initial.2, ← hv] at hwave
  have hp : EqOn (spatialPower γ (wave u)) (power γ (wave u)) (Ico 0 T) :=
    fun _ ht => (hs.spatialPower_eq ha hb hG hg hγ ht).2
  have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hbl.1
  refine ⟨hbl.1, hc, hs.initial_estimates ha hb hw, hwave,
    fun _ ht q => hs.all_domains ha hb ht q, hs.multiplier_smooth ha hb hG hg hG hg,
    ?_, ⟨hi.congr_fun hp.symm measurableSet_Ico, E, hec, he0, htend, ?_⟩,
    he.congr (hev.mono fun _ ht n => congrArg (freq n * ·) (hs.coefficients ha hb ht n).1)
      (hev.mono fun _ ht n => (hs.coefficients ha hb ht n).2),
    hne, (hs.blowup_iff ha hb).mp hbl⟩
  · intro t ht
    obtain ⟨hi', he'⟩ := hs.spatialPower_eq ha hb hG hg hγ ht
    exact ⟨hs.power_summable ha hb hG hg ht, hi', he',
      hs.spatial_energy_derivative ha hb hG hg hγ ht,
      hs.spatial_energy_balance ha hb hG hg hγ ht⟩
  · rw [setIntegral_congr_fun measurableSet_Ico hp]
    exact heq

/-- The spectral and physical conclusions use the same input modes and time. -/
theorem singularity_of_weighted_modes (hT : 0 < T) (hx : RapidOn T x) (hv : RapidOn T v)
    (dx : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => x s n) (freq n * v t n) (Ici 0) t)
    (dv : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => v s n)
      (-(freq n * (1 + modalStrain x t)) * x t n - 2 * γ (freq n) * v t n) (Ici 0) t)
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (hw : AllWeights φ (unweight x 0) (slots v 0))
    (hc : 0 < c) (he : Escape.Escapes (𝓝[<] T) x v c) :
    Solves γ (Ico 0 T) (unweight x 0) (slots v 0) (unweight x) (slots v) ∧
    SmoothRealization T (unweight x) (slots v) ∧ Blowup T (unweight x) (slots v) ∧
    (∀ t ∈ Ico 0 T, ∀ n, freq n * coeff (wave (unweight x) t) n = x t n ∧
      coeff (velocity (wave (unweight x)) t) n = v t n) ∧
    PhysicalSingularity γ φ T c (wave (unweight x)) := by
  have hs := solves_of_weighted_modes hT hx hv dx dv
  have ha : RapidOn T (positiveModes (unweight x)) := hx.div_freq
  have hb : RapidOn T (positiveModes (slots v)) := hv
  have h := hs.singularity ha hb hG hg hγ hw hc
    (he.congr (Eventually.of_forall (freq_mul_unweight x)) (Eventually.of_forall fun _ _ => rfl))
  refine ⟨hs, hs.smooth_of_rapid ha hb hG hg, (hs.blowup_iff ha hb).mpr h.blowup, ?_, h⟩
  intro t ht n
  obtain ⟨hu, hv'⟩ := hs.coefficients ha hb ht n
  exact ⟨(congrArg (freq n * ·) hu).trans (freq_mul_unweight x t n), hv'⟩

end Damping.String
