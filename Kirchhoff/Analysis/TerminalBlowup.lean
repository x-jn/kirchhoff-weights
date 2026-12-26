module

public import Kirchhoff.Analysis.Terminal
public import Kirchhoff.Analysis.Trace
public import Kirchhoff.PDE.Consequences
public import Kirchhoff.PDE.Sobolev

@[expose] public section

/-!
# The terminal limit in the original variables

A single extraction supplies the initial data, the common time interval and the
wave. The field is reconstructed after the change of scale. We identify the two
time-dependent amplitudes and the doubled energy before drawing the conclusions
in the energy topology.
-/

noncomputable section

namespace Kirchhoff.Terminal.Approximation

open Set Filter
open scoped Topology ContDiff

variable {β E : ℝ} {P : Approximation β E} {w : P.Extraction}

/-- Time of loss of regularity in the original equation. -/
def Extraction.endTime (w : P.Extraction) : ℝ := √(β - w.B) * w.T

/-- Physical displacement, reconstructed from normalized modes. -/
def Extraction.wave (w : P.Extraction) : ℝ → ℝ → ℝ :=
  reconstruct (Rescale.X (β - w.B) w.x)

/-- The corresponding initial velocity. -/
def Extraction.initVelocity (w : P.Extraction) : ℝ → ℝ :=
  sineSeries (Rescale.V (β - w.B) w.v 0)

namespace Witness

theorem wave_time_pos (h : Witness w) : 0 < w.endTime :=
  Rescale.terminal_pos h.coeff_pos h.pos

theorem wave_modes (h : Witness w) :
    ModalSolution 1 w.endTime (Rescale.X (β - w.B) w.x) (Rescale.V (β - w.B) w.v) :=
  Rescale.normalize h.coeff_pos h.solution

theorem wave_formula (h : Witness w) {t : ℝ} (ht : t ∈ Ico 0 w.endTime) (y : ℝ) :
    w.wave t y = (β - w.B) ^ (-(1 / 2 : ℝ)) * reconstruct w.x (t / √(β - w.B)) y :=
  Rescale.reconstruct_rpow h.coeff_pos h.solution.rapidX ht y

theorem wave_velocity (h : Witness w) {t : ℝ} (ht : t ∈ Ico 0 w.endTime) (y : ℝ) :
    velocity w.wave t y = velocity (reconstruct w.x) (t / √(β - w.B)) y / (β - w.B) := by
  rw [Extraction.wave, h.wave_modes.velocity_eq ht,
    h.solution.velocity_eq (Rescale.time_mem h.coeff_pos ht)]
  exact Rescale.sineSeries_V h.coeff_pos h.solution.rapidV ht y

theorem wave_coefficient (h : Witness w) {t : ℝ} (ht : t ∈ Ico 0 w.endTime) :
    1 + strain (w.wave t) = (β - w.B + strain (reconstruct w.x (t / √(β - w.B)))) /
      (β - w.B) := by
  rw [Extraction.wave, h.wave_modes.strain_eq ht,
    h.solution.strain_eq (Rescale.time_mem h.coeff_pos ht)]
  exact Rescale.coefficient h.coeff_pos h.solution.rapidX ht

theorem wave_energy (h : Witness w) {t : ℝ} (ht : t ∈ Ico 0 w.endTime) :
    doubledEnergy w.wave t = (E + w.G + β * w.B - w.B ^ 2 / 2) / (β - w.B) ^ 2 := by
  rw [Extraction.wave, h.wave_modes.doubledEnergy_eq_modal ht,
    Rescale.energy h.coeff_pos h.solution ht, h.energy _ (Rescale.time_mem h.coeff_pos ht)]

theorem wave_data (h : Witness w) (k : ℕ) :
    InDomain k (w.wave 0) ∧ InDomain k w.initVelocity :=
  h.wave_modes.initial_data h.wave_time_pos k

theorem wave_smooth (h : Witness w) : SmoothSolution w.wave w.endTime (w.wave 0) w.initVelocity :=
  h.wave_modes.smoothSolution h.wave_time_pos

theorem wave_unique (h : Witness w) {u : ℝ → ℝ → ℝ} {S t y : ℝ}
    (hu : SmoothSolution u S (w.wave 0) w.initVelocity)
    (ht : t ∈ Ico 0 w.endTime) (hs : t ∈ Ico 0 S) (hy : y ∈ Icc 0 Real.pi) :
    w.wave t y = u t y :=
  h.wave_smooth.unique hu ht hs hy

theorem wave_domains (h : Witness w) {t : ℝ} (ht : t ∈ Ico 0 w.endTime) (s : ℝ) :
    InDomain s (w.wave t) ∧ InDomain s (velocity w.wave t) :=
  h.wave_modes.inDomain ht s

theorem wave_escape (h : Witness w) :
    ∃ c > 0, Escape.Escapes (𝓝[<] w.endTime)
      (Rescale.X (β - w.B) w.x) (Rescale.V (β - w.B) w.v) c :=
  Rescale.escapes h.coeff_pos (half_pos P.hE.1) h.escapes

/-- The terminal conclusion holds for the full left filter. -/
theorem wave_terminal (h : Witness w) :
    NoStrongTrace w.wave w.endTime ∧ ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1 / 2 + σ) (w.wave t) + normSq σ (velocity w.wave t))
        (𝓝[<] w.endTime) atTop := by
  obtain ⟨c, hc, he⟩ := h.wave_escape
  exact h.wave_modes.terminal h.wave_time_pos hc he

/-- No longer classical evolution exists for these data. -/
theorem wave_maximal (h : Witness w) :
    IsGreatest (smoothLifespans (w.wave 0) w.initVelocity) w.endTime :=
  h.wave_smooth.isGreatest_lifespan h.wave_time_pos h.wave_terminal.1

/-- Every subsequence of times approaching the endpoint still loses compactness. -/
theorem wave_no_strong_subsequence (h : Witness w)
    {p q : ℕ → ℝ} (hpq : Summable (fun n => p n ^ 2 + q n ^ 2))
    {ι : Type*} {f : ι → ℝ} {k : Filter ι} [k.NeBot] (hf : Tendsto f k (𝓝[<] w.endTime)) :
    ¬ Tendsto (fun j => ∑' n, energyDiff w.wave (f j) p q n) k (𝓝 0) := by
  obtain ⟨c, hc, he⟩ := h.wave_escape
  exact h.wave_modes.no_strong_subsequence h.wave_time_pos hc he hpq hf

/-- All four existential witnesses are explicit functions of the same extraction. -/
theorem classicalBlowup (h : Witness w) : ClassicalBlowup :=
  ⟨w.endTime, w.wave 0, w.initVelocity, w.wave, h.wave_time_pos, h.wave_data,
    h.wave_smooth, fun _ ht s _ => h.wave_domains ht s,
    fun _ ht => h.wave_modes.doubledEnergy_eq_initial ht, h.wave_terminal⟩

theorem wave_energy_domains (h : Witness w) (t : ℝ) (ht : t ∈ Ico 0 w.endTime) :
    InDomain (1 / 2) (w.wave t) ∧ InDomain 0 (velocity w.wave t) :=
  ⟨(h.wave_domains ht _).1, (h.wave_domains ht _).2⟩

/-- Both the weak trace and the energy gap live in the actual Dirichlet graph
space and the real Lebesgue space. -/
theorem wave_weak_trace (h : Witness w) :
    ∃ z : Dirichlet.EnergySpace,
      Tendsto (fun t => toWeakSpace ℝ _ (Trace.view
        (Dirichlet.physicalPath w.wave w.endTime h.wave_energy_domains t)))
        (𝓝[<] w.endTime) (𝓝 (toWeakSpace ℝ _ (Trace.view z))) ∧
      ‖z.1.val.2‖ ^ 2 = w.B / (β - w.B) ∧
      ‖z.2‖ ^ 2 = w.G / (β - w.B) ^ 2 ∧
      (∀ t ∈ Ico 0 w.endTime, doubledEnergy w.wave t -
        (‖z.2‖ ^ 2 + ‖z.1.val.2‖ ^ 2 + (‖z.1.val.2‖ ^ 2) ^ 2 / 2) =
        E / (β - w.B) ^ 2) ∧ 0 < E / (β - w.B) ^ 2 :=
  h.weak_graph_trace h.wave_energy_domains

theorem wave_no_strong_graph_subsequence (h : Witness w)
    {ι : Type*} {k : Filter ι} [k.NeBot] {f : ι → ℝ} (hf : Tendsto f k (𝓝[<] w.endTime))
    (z : Dirichlet.EnergySpace) :
    ¬ Tendsto (Dirichlet.physicalPath w.wave w.endTime h.wave_energy_domains ∘ f) k (𝓝 z) :=
  h.no_strong_graph_subsequence h.wave_energy_domains hf z

/-- Ordinary Sobolev norms remain finite before the endpoint and diverge on
the same full left filter as the spectral norms. -/
theorem wave_ordinary (h : Witness w) {s : ℝ} (hs : 0 < s) :
    (∀ t ∈ Ico 0 w.endTime,
      Sobolev.ordinarySq (1 + s) (w.wave t) + Sobolev.ordinarySq s (velocity w.wave t) ≠ ⊤) ∧
    Tendsto (fun t => Sobolev.pairNorm s (w.wave t) (velocity w.wave t))
      (𝓝[<] w.endTime) atTop := by
  obtain ⟨c, hc, he⟩ := h.wave_escape
  exact ⟨fun _ ht => h.wave_modes.ordinary_finite ht s,
    h.wave_modes.ordinary_norm_tendsto h.wave_time_pos hc he hs⟩

/-- A fixed frequency is either absent from every finite system or belongs
to a strictly earlier generation for all sufficiently large truncations. -/
private theorem endpoint_envelope (w : P.Extraction) {p q : ℕ → ℝ}
    (hp : ∀ n, Tendsto (fun N => P.X (w.φ N) (Duration.start (P.d (w.φ N)) (w.φ N)) n)
      atTop (𝓝 (p n)))
    (hq : ∀ n, Tendsto (fun N => P.V (w.φ N) (Duration.start (P.d (w.φ N)) (w.φ N)) n)
      atTop (𝓝 (q n))) (n : ℕ) :
    |p n| ≤ P.A n ∧ |q n| ≤ P.A n := by
  have hev : ∀ᶠ N in atTop,
      |P.X (w.φ N) (Duration.start (P.d (w.φ N)) (w.φ N)) n| ≤ P.A n ∧
      |P.V (w.φ N) (Duration.start (P.d (w.φ N)) (w.φ N)) n| ≤ P.A n := by
    by_cases hn : ∃ j, n ∈ P.slot j
    · obtain ⟨j, hj⟩ := hn
      filter_upwards [w.strict.tendsto_atTop.eventually (eventually_gt_atTop j)] with N hN
      exact P.terminal _ n (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hN, hj⟩)
    · filter_upwards with N
      have he : n ∉ endSet P.slot (w.φ N + 1) := by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hmem
        exact hn ⟨j, hj⟩
      obtain ⟨hx, hv⟩ := P.support _ (Duration.start (P.d (w.φ N)) (w.φ N)) n he
      rw [hx, hv, abs_zero]
      exact ⟨P.nonneg n, P.nonneg n⟩
  exact ⟨le_of_tendsto (hp n).abs (hev.mono fun _ hN => hN.1),
    le_of_tendsto (hq n).abs (hev.mono fun _ hN => hN.2)⟩

private theorem rapid_terminal (P : Approximation β E) {p : ℕ → ℝ}
    (hp : ∀ n, |p n| ≤ P.A n) (c : ℝ) : RapidOn 1 (fun _ n => p n / c) := by
  intro τ _ k
  refine ⟨_, (P.rapid k).div_const |c|, fun _ _ n => ?_⟩
  rw [abs_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hp n)
    (pow_nonneg (freq_pos n).le _)) (abs_nonneg _)

private theorem zero_mem_unit : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩

private theorem terminal_domains {a : ℕ → ℝ} (ha : RapidOn 1 (fun _ => a)) (s : ℝ) :
    InDomain s (displacement a) := by
  have hs := ha.summable zero_mem_unit
  refine ⟨memLp_displacement hs, ?_⟩
  apply (ha.div_freq.summable_rpow_sq zero_mem_unit (2 * s)).congr
  intro n
  rw [mode, coeff_displacement hs]

private theorem sine_as_displacement (q : ℕ → ℝ) :
    sineSeries q = displacement (fun n => freq n * q n) := by
  unfold displacement
  congr 1
  funext n
  exact (mul_div_cancel_left₀ _ (freq_ne_zero n)).symm

/-- The coordinate limits have smooth Dirichlet representatives in every
power domain. These are properties of the weak trace alone. -/
theorem wave_trace_profiles (h : Witness w) :
    ∃ f g : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      f 0 = 0 ∧ f Real.pi = 0 ∧ g 0 = 0 ∧ g Real.pi = 0 ∧
      (∀ s : ℝ, InDomain s f ∧ InDomain s g) ∧
      (∀ n, Tendsto (fun t => freq n * coeff (w.wave t) n) (𝓝[<] w.endTime)
         (𝓝 (freq n * coeff f n)) ∧
       Tendsto (fun t => coeff (velocity w.wave t) n) (𝓝[<] w.endTime)
         (𝓝 (coeff g n))) ∧
      strain f = w.B / (β - w.B) ∧
      (∫ y in Ioo 0 Real.pi, g y ^ 2) = w.G / (β - w.B) ^ 2 ∧
      ∃ (hf : InDomain (1 / 2) f) (hg : InDomain 0 g),
        Tendsto (fun t => toWeakSpace ℝ _ (Trace.view
          (Dirichlet.physicalPath w.wave w.endTime h.wave_energy_domains t)))
          (𝓝[<] w.endTime)
          (𝓝 (toWeakSpace ℝ _ ((hf.1.toLp f, Dirichlet.applyPower _ _ hf), hg.1.toLp g))) := by
  obtain ⟨p, q, hp, hq, hx, hv, hB, hG⟩ := w.endpoints h.pos
  have hp' := rapid_terminal P (p := p) (fun n => (endpoint_envelope w hp hq n).1) (√(β - w.B))
  have hq' := rapid_terminal P (p := q) (fun n => (endpoint_envelope w hp hq n).2) (β - w.B)
  let a (n : ℕ) := p n / √(β - w.B)
  let d (n : ℕ) := q n / (β - w.B)
  have ha : Summable a := hp'.summable zero_mem_unit
  have hd : Summable d := hq'.summable zero_mem_unit
  refine ⟨displacement a, sineSeries d, hp'.smooth_displacement zero_mem_unit, ?_, displacement_zero _,
    displacement_pi _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hq'.smooth_sineSeries zero_mem_unit
  · rw [sine_as_displacement, displacement_zero]
  · rw [sine_as_displacement, displacement_pi]
  · intro s
    rw [sine_as_displacement]
    exact ⟨terminal_domains hp' s, terminal_domains hq'.mul_freq s⟩
  · intro n
    have hm : ∀ᶠ t in 𝓝[<] w.endTime, t ∈ Ico 0 w.endTime := Ico_mem_nhdsLT h.wave_time_pos
    obtain ⟨hx', hv'⟩ := Rescale.limits h.coeff_pos hx hv n
    rw [freq_mul_coeff_displacement ha, coeff_sineSeries hd]
    exact ⟨hx'.congr' (hm.mono fun _ ht => (h.wave_modes.coeff_x ht n).symm),
      hv'.congr' (hm.mono fun _ ht => (h.wave_modes.coeff_v ht n).symm)⟩
  · exact (hasSum_strain_displacement ha).unique (Rescale.terminal_sums h.coeff_pos hB hG).1
  · exact (hasSum_sineSeries_sq hd).unique (Rescale.terminal_sums h.coeff_pos hB hG).2
  · have hf : InDomain (1 / 2) (displacement a) := terminal_domains hp' _
    have hg : InDomain 0 (sineSeries d) := by
      rw [sine_as_displacement]
      exact terminal_domains hq'.mul_freq _
    refine ⟨hf, hg, ?_⟩
    let z : Dirichlet.EnergySpace :=
      (⟨(hf.1.toLp _, Dirichlet.applyPower _ _ hf), Dirichlet.applyPower_spec hf⟩, hg.1.toLp _)
    have hz : Dirichlet.coordinates z = Trace.normalized h.coeff_pos hB hG := by
      rw [Dirichlet.coordinates_apply]
      refine Prod.ext (lp.ext <| funext fun n => ?_) (lp.ext <| funext fun n => ?_)
      · exact ((Dirichlet.power_iff_repr hf.1).mp (Dirichlet.applyPower_spec hf) n).trans
          ((mode_half _ _).trans (freq_mul_coeff_displacement ha n))
      · exact (sineBasis_repr_toLp hg.1 n).trans (coeff_sineSeries hd n)
    have hw := (h.weak_trace_of_coordinates h.wave_energy_domains hx hv hB hG).1
    rw [← hz] at hw
    have hlim := (WeakSpace.map Trace.synthesize).continuous.continuousAt.tendsto.comp hw
    change Tendsto (fun t => toWeakSpace ℝ _
      (Trace.synthesize (energyPath w.wave w.endTime h.wave_energy_domains t)))
      (𝓝[<] w.endTime) (𝓝 (toWeakSpace ℝ _
        (Trace.view (Dirichlet.coordinates.symm (Dirichlet.coordinates z))))) at hlim
    simp only [view_path h.wave_energy_domains, Dirichlet.coordinates.symm_apply_apply] at hlim
    exact hlim

end Witness

/-- Finite unforced trajectories with the stated uniform estimates suffice. -/
theorem classicalBlowup (P : Approximation β E) : ClassicalBlowup := by
  obtain ⟨w, hw⟩ := P.limit
  exact hw.classicalBlowup

end Kirchhoff.Terminal.Approximation
