module

public import Kirchhoff.Analysis.RateClock
public import Kirchhoff.Analysis.GevreyTrace

@[expose] public section

/-!
# Joint terminal statements for a single solution

The terminal profiles are represented by smooth functions on the spatial
interval. They give both the coordinate limits and the weak limit in the
Dirichlet graph. The energy defect is computed from these same functions.
-/

noncomputable section

namespace Kirchhoff

open Set Filter
open scoped Topology ContDiff

/-- The energy of the limiting displacement and velocity uses exactly the
spatial derivative and the Lebesgue measure in the original equation. -/
def profileEnergy (f g : ℝ → ℝ) : ℝ :=
  (∫ y in Ioo 0 Real.pi, g y ^ 2) + strain f + strain f ^ 2 / 2

/-- Smooth representatives of the weak terminal trace and the precise gap
between its energy and the conserved energy. -/
def SmoothTrace (β E T : ℝ) (u : ℝ → ℝ → ℝ)
    (hdom : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t)) : Prop :=
  ∃ (B G : ℝ) (f g : ℝ → ℝ),
    B ∈ Icc 0 (β / 2) ∧ 0 ≤ G ∧ 0 < β - B ∧
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
    f 0 = 0 ∧ f Real.pi = 0 ∧ g 0 = 0 ∧ g Real.pi = 0 ∧
    (∀ s : ℝ, InDomain s f ∧ InDomain s g) ∧
    (∀ n, Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (freq n * coeff f n)) ∧
      Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (coeff g n))) ∧
    strain f = B / (β - B) ∧
    (∫ y in Ioo 0 Real.pi, g y ^ 2) = G / (β - B) ^ 2 ∧
    profileEnergy f g = (G + β * B - B ^ 2 / 2) / (β - B) ^ 2 ∧
    (∀ t ∈ Ico 0 T, doubledEnergy u t = (E + G + β * B - B ^ 2 / 2) / (β - B) ^ 2) ∧
    (∀ t ∈ Ico 0 T, doubledEnergy u t - profileEnergy f g = E / (β - B) ^ 2) ∧
    0 < E / (β - B) ^ 2 ∧
    ∃ (hf : InDomain (1 / 2) f) (hg : InDomain 0 g),
      Tendsto (fun t => toWeakSpace ℝ _ (Trace.view (Dirichlet.physicalPath u T hdom t)))
        (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ ((hf.1.toLp f, Dirichlet.applyPower _ _ hf), hg.1.toLp g)))

/-- Quantitative spectral blow-up, weak convergence with an energy deficit,
loss of strong compactness, ordinary Sobolev divergence and uniqueness hold
for one wave on its maximal interval of smooth existence. The parameters
`β` and `E` enter the energy formula of the weak trace. -/
def StrengthenedBlowup (β E : ℝ) : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (hs : SmoothSolution u T u₀ u₁),
    0 < T ∧
    (∀ k : ℕ, InDomain k u₀ ∧ InDomain k u₁) ∧
    (∀ t ∈ Ico 0 T, ∀ s : ℝ, InDomain s (u t) ∧ InDomain s (velocity u t)) ∧
    (∀ t ∈ Ico 0 T, doubledEnergy u t = doubledEnergy u 0) ∧
    NoStrongTrace u T ∧
    Rate.TwoSided T u ∧
    SmoothTrace β E T u hs.energy_domains ∧
    (∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[<] T) → ∀ z : Dirichlet.EnergySpace,
      ¬ Tendsto (Dirichlet.physicalPath u T hs.energy_domains ∘ r) atTop (𝓝 z)) ∧
    (∀ s : ℝ, 0 < s →
      (∀ t ∈ Ico 0 T, Sobolev.ordinarySq (1 + s) (u t) +
        Sobolev.ordinarySq s (velocity u t) ≠ ⊤) ∧
      Tendsto (fun t => Sobolev.pairNorm s (u t) (velocity u t)) (𝓝[<] T) atTop) ∧
    (∀ (S : ℝ) (v : ℝ → ℝ → ℝ), SmoothSolution v S u₀ u₁ →
      ∀ t ∈ Ico 0 T, t ∈ Ico 0 S → ∀ y ∈ Icc 0 Real.pi,
        u t y = v t y ∧ velocity u t y = velocity v t y) ∧
    IsGreatest (smoothLifespans u₀ u₁) T

/-- A single wave with a positive order-three radius. This radius works
at every individual preterminal time and for the weak terminal profiles. -/
def GevreyStrengthened (β E : ℝ) : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (h : SmoothBreakdown T u₀ u₁ u) (r : ℝ), 0 < r ∧
    GevreyData 3 r u₀ u₁ ∧
    (∀ t ∈ Ico 0 T, GevreyData 3 r (u t) (velocity u t)) ∧
    (∀ f g : ℝ → ℝ, (∀ n, Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T)
      (𝓝 (freq n * coeff f n)) ∧
      Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (coeff g n))) →
      GevreyData 3 r f g) ∧
    Rate.TwoSided T u ∧
    SmoothTrace β E T u h.smooth.energy_domains ∧
    (∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[<] T) → ∀ z : Dirichlet.EnergySpace,
      ¬ Tendsto (Dirichlet.physicalPath u T h.smooth.energy_domains ∘ r) atTop (𝓝 z)) ∧
    (∀ s : ℝ, 0 < s →
      (∀ t ∈ Ico 0 T, Sobolev.ordinarySq (1 + s) (u t) +
        Sobolev.ordinarySq s (velocity u t) ≠ ⊤) ∧
      Tendsto (fun t => Sobolev.pairNorm s (u t) (velocity u t)) (𝓝[<] T) atTop)

theorem GevreyStrengthened.range {β E : ℝ} (h : GevreyStrengthened β E) :
    ∃ T u₀ u₁ u, SmoothBreakdown T u₀ u₁ u ∧
      ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 3 ≤ s → GevreyData s r u₀ u₁ := by
  obtain ⟨T,u₀,u₁,u,hs,r,hr,hd,_⟩ := h
  exact ⟨T,u₀,u₁,u,hs,r,hr,fun _ h₁ => hd.mono (by norm_num) h₁ hr.le⟩

theorem GevreyStrengthened.strengthened {β E : ℝ} (h : GevreyStrengthened β E) :
    StrengthenedBlowup β E := by
  obtain ⟨T,u₀,u₁,u,w,_,_,_,_,_,hr,ht,hg,hs⟩ := h
  exact ⟨T,u₀,u₁,u,w.smooth,w.positive,w.data,w.domains,w.conserved,w.noTrace,
    hr,ht,hg,hs,w.unique,w.maximal⟩

variable {β E : ℝ}

/-- The lower rate gives the full limit for every real positive exponent. -/
theorem StrengthenedBlowup.classical (h : StrengthenedBlowup β E) : ClassicalBlowup := by
  obtain ⟨T, u₀, u₁, u, hs, hT, hd, hdom, he, ht, hr, _⟩ := h
  exact ⟨T, u₀, u₁, u, hT, hd, hs, fun t h s _ => hdom t h s, he, ht,
    fun _ hσ => hr.tendsto hσ⟩

namespace Terminal.Approximation

variable {P : Approximation β E} {w : P.Extraction}

/-- Compute the weak profile's doubled energy at the very same offsets used
in normalizing the solution. -/
theorem Witness.smoothTrace (hw : Witness w) :
    SmoothTrace β E w.endTime w.wave hw.wave_energy_domains := by
  obtain ⟨f, g, hf, hg, hf₀, hfπ, hg₀, hgπ, hd, hm, hB, hG, ht⟩ := hw.wave_trace_profiles
  have hb := hw.coeff_pos
  have he : profileEnergy f g = (w.G + β * w.B - w.B ^ 2 / 2) / (β - w.B) ^ 2 := by
    rw [profileEnergy, hB, hG]
    field_simp
    ring
  refine ⟨w.B, w.G, f, g, w.B_bound, w.G_bound.1, hb, hf, hg, hf₀, hfπ, hg₀, hgπ,
    hd, hm, hB, hG, he, fun _ h => hw.wave_energy h, ?_, div_pos P.hE.1 (sq_pos_of_pos hb), ht⟩
  intro t h
  rw [hw.wave_energy h, he]
  ring

/-- All terminal statements are proved on one extraction. -/
theorem Witness.strengthened (hw : Witness w) (hr : Rate.TwoSided w.endTime w.wave) :
    StrengthenedBlowup β E := by
  refine ⟨w.endTime, w.wave 0, w.initVelocity, w.wave, hw.wave_smooth, hw.wave_time_pos,
    hw.wave_data, fun _ h => hw.wave_domains h,
    fun _ h => hw.wave_modes.doubledEnergy_eq_initial h, hw.wave_terminal.1, hr,
    hw.smoothTrace, fun _ h => hw.wave_no_strong_graph_subsequence h,
    fun _ hs => hw.wave_ordinary hs, ?_, hw.wave_maximal⟩
  exact fun _ _ hv _ ht hs _ hy =>
    ⟨hw.wave_unique hv ht hs hy, hw.wave_smooth.unique_velocity hv ht hs hy⟩

/-- The spectral weight uses the same extraction as all terminal conclusions. -/
theorem Witness.gevreyStrengthened (hw : Witness w) (hr : Rate.TwoSided w.endTime w.wave)
    {r : ℝ} (hp : 0 < r)
    (hh : Summable (fun n => Real.exp (2*r*freq n ^ (1/(3:ℝ):ℝ)) * P.A n ^ 2)) :
    GevreyStrengthened β E := by
  have hd : SmoothBreakdown w.endTime (w.wave 0) w.initVelocity w.wave :=
    ⟨hw.wave_time_pos, hw.wave_data, hw.wave_smooth, fun _ h => hw.wave_domains h,
     fun _ h => hw.wave_modes.doubledEnergy_eq_initial h, hw.wave_terminal.1,
     fun _ hσ => hr.tendsto hσ, fun _ _ hv _ ht hs _ hy =>
       ⟨hw.wave_unique hv ht hs hy, hw.wave_smooth.unique_velocity hv ht hs hy⟩, hw.wave_maximal⟩
  exact ⟨w.endTime, w.wave 0, w.initVelocity, w.wave, hd, r, hp, hw.gevrey hh,
    fun _ h => hw.gevrey_at hh h, fun _ _ hm => hw.gevrey_trace hh hm,
    hr, hw.smoothTrace, fun _ h => hw.wave_no_strong_graph_subsequence h,
    fun _ hs => hw.wave_ordinary hs⟩

set_option linter.concreteInstances false

/-- Sufficient finite-system data include the identities of the integer slots
and of the two generation-duration envelopes. -/
theorem strengthened {a l u f g : ℝ} {J C R : ℕ} {Ω : Cascade.Label → ℝ}
    [Cascade.Growth] [Cascade.Speed a] (P : Approximation β E) (h : Cascade.Frequencies.Admissible R Ω)
    (ha : 1 < a) (hJ : 1 ≤ J) (hl : 0 < l) (hu : 0 < u) (hf : 0 < f) (hg : 0 < g)
    (hslot : P.slot = Cascade.Frequencies.slot h.embedding)
    (hlo : P.lo = Clock.lower J a R l)
    (hhi : P.hi = Clock.upper J C a R u)
    (hΩ : ∀ i : Cascade.Label, f * a^i.1 ≤ Ω i ∧ Ω i ≤ g * a^i.1) :
    StrengthenedBlowup β E := by
  obtain ⟨w, hw, hr⟩ := P.limit_with_rate h ha hJ hl hu hf hg hslot hlo hhi hΩ
  exact hw.strengthened hr

end Terminal.Approximation
end Kirchhoff
