module

public import Kirchhoff.Gevrey.FixedTerminalData

@[expose] public section

/-!
# Breakdown from finite trajectories at fixed energy

If the passive square sum is small compared to the fixed, positive energy,
coordinatewise terminal convergence forces a positive energy loss. The defect
criterion then gives escape and blowup on the full left filter. No bound
involving a specific clock, nor any terminal offset equation, is used.

The reconstruction and physical trace arguments adapt Jianuo Xu,
`Analysis/Trace` and `Analysis/TerminalBlowup`, version
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.FixedTerminal

open Set Filter
open scoped Topology ContDiff

variable {β E : ℝ}

/-- Fixed-energy terminal conclusions for a single smooth solution. -/
structure Profile (β E T : ℝ) (u : ℝ → ℝ → ℝ) (f g : ℝ → ℝ)
    (hdom : ∀ t ∈ Ico 0 T, InDomain (1 / 2) (u t) ∧ InDomain 0 (velocity u t)) : Prop where
  smooth : ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g
  boundary : f 0 = 0 ∧ f Real.pi = 0 ∧ g 0 = 0 ∧ g Real.pi = 0
  domains : ∀ s : ℝ, InDomain s f ∧ InDomain s g
  limits : ∀ n, Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (freq n * coeff f n)) ∧
    Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (coeff g n))
  weak : ∃ (hf : InDomain (1 / 2) f) (hg : InDomain 0 g),
    Tendsto (fun t => toWeakSpace ℝ _ (Trace.view (Dirichlet.physicalPath u T hdom t)))
      (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ ((hf.1.toLp f, Dirichlet.applyPower _ _ hf), hg.1.toLp g)))
  energy : ∀ t ∈ Ico 0 T, doubledEnergy u t = E / β ^ 2
  defect : 0 < (E / 2) / β ^ 2 ∧ ∀ t ∈ Ico 0 T,
    (E / 2) / β ^ 2 ≤ doubledEnergy u t -
      ((∫ y in Ioo 0 Real.pi, g y ^ 2) + strain f + strain f ^ 2 / 2)
  noStrong : ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[<] T) → ∀ z : Dirichlet.EnergySpace,
    ¬ Tendsto (Dirichlet.physicalPath u T hdom ∘ r) atTop (𝓝 z)

/-- One solution for every order and every positive radius, including its
weak terminal representatives. -/
def Strengthened (β E : ℝ) : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (h : SmoothBreakdown T u₀ u₁ u) (f g : ℝ → ℝ),
    Profile β E T u f g h.smooth.energy_domains ∧
    (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → GevreyData s r u₀ u₁ ∧
      (∀ t ∈ Ico 0 T, GevreyData s r (u t) (velocity u t)) ∧ GevreyData s r f g) ∧
    (∀ s : ℝ, 0 < s →
      (∀ t ∈ Ico 0 T, Sobolev.ordinarySq (1 + s) (u t) +
        Sobolev.ordinarySq s (velocity u t) ≠ ⊤) ∧
      Tendsto (fun t => Sobolev.pairNorm s (u t) (velocity u t)) (𝓝[<] T) atTop)

theorem Strengthened.g2 (h : Strengthened β E) : G2 := by
  obtain ⟨T, u₀, u₁, u, hu, _, _, _, hg, _⟩ := h
  exact ⟨T, u₀, u₁, u, hu, fun s hs => ⟨1, zero_lt_one, (hg s hs 1 zero_lt_one).1⟩⟩

namespace Approximation

variable {P : Approximation β E}

private theorem squares {p : ℕ → ℝ} (hp : ∀ n, |p n| ≤ P.A n) :
    Summable (fun n => p n ^ 2) ∧ (∑' n, p n ^ 2) ≤ ∑' n, P.A n ^ 2 := by
  have h (n : ℕ) : p n ^ 2 ≤ P.A n ^ 2 := sq_le_sq.mpr ((hp n).trans (le_abs_self _))
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg (p n)) h P.square
  exact ⟨hs, hs.tsum_le_tsum h P.square⟩

namespace Trajectory

variable (w : P.Trajectory)

theorem p_sq : Summable (fun n => w.p n ^ 2) :=
  (squares (P := P) (fun n => (w.terminal n).1)).1

theorem q_sq : Summable (fun n => w.q n ^ 2) :=
  (squares (P := P) (fun n => (w.terminal n).2)).1

/-- The terminal state carries at most half the conserved energy. -/
theorem phase_bound : Escape.phaseEnergy β w.p w.q ≤ E / 2 := by
  have hp := (squares (P := P) (fun n => (w.terminal n).1)).2
  have hq := (squares (P := P) (fun n => (w.terminal n).2)).2
  have hp0 : 0 ≤ ∑' n, w.p n ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hp1 : (∑' n, w.p n ^ 2) ≤ 1 := by linarith [P.small, P.hE.2]
  unfold Escape.phaseEnergy
  nlinarith only [hp, hq, P.small, mul_le_mul_of_nonneg_right P.hβ.2 hp0,
    mul_le_mul_of_nonneg_right hp1 hp0]

/-- The energy deficit implies escape before the normalization. -/
theorem escapes : ∃ c > 0, Escape.Escapes (𝓝[<] w.T) w.x w.v c := by
  have ht : ∀ᶠ t in 𝓝[<] w.T, t ∈ Ico 0 w.T := Ico_mem_nhdsLT w.pos
  refine Escape.exists_escape_of_defect (E := E) P.hβ.1 w.lim_x w.lim_v ?_ ?_
    (w.phase_bound.trans_lt (half_lt_self P.hE.1))
  · exact ht.mono fun _ h =>
      ⟨w.solution.rapidX.square.summable h, w.solution.rapidV.square.summable h⟩
  · exact ht.mono w.energy

def endTime : ℝ := √β * w.T

def wave : ℝ → ℝ → ℝ := reconstruct (Rescale.X β w.x)

def initVelocity : ℝ → ℝ := sineSeries (Rescale.V β w.v 0)

def profile : ℝ → ℝ := displacement (fun n => w.p n / √β)

def speed : ℝ → ℝ := sineSeries (fun n => w.q n / β)

theorem positive : 0 < w.endTime := Rescale.terminal_pos P.hβ.1 w.pos

theorem modes : ModalSolution 1 w.endTime (Rescale.X β w.x) (Rescale.V β w.v) :=
  Rescale.normalize P.hβ.1 w.solution

theorem wave_energy {t : ℝ} (ht : t ∈ Ico 0 w.endTime) :
    doubledEnergy w.wave t = E / β ^ 2 := by
  rw [wave, w.modes.doubledEnergy_eq_modal ht, Rescale.energy P.hβ.1 w.solution ht,
    w.energy _ (Rescale.time_mem P.hβ.1 ht)]

theorem wave_escape : ∃ c > 0, Escape.Escapes (𝓝[<] w.endTime)
    (Rescale.X β w.x) (Rescale.V β w.v) c := by
  obtain ⟨c, hc, he⟩ := w.escapes
  exact Rescale.escapes P.hβ.1 hc he

/-- The same extracted trajectory gives genuine maximal smooth blowup. -/
theorem breakdown : SmoothBreakdown w.endTime (w.wave 0) w.initVelocity w.wave := by
  obtain ⟨c, hc, he⟩ := w.wave_escape
  obtain ⟨hnt, hd⟩ := w.modes.terminal w.positive hc he
  have hs : SmoothSolution w.wave w.endTime (w.wave 0) w.initVelocity :=
    w.modes.smoothSolution w.positive
  refine ⟨w.positive, w.modes.initial_data w.positive, hs, fun _ ht => w.modes.inDomain ht,
    fun _ ht => w.modes.doubledEnergy_eq_initial ht, hnt, hd, ?_,
    hs.isGreatest_lifespan w.positive hnt⟩
  exact fun _ _ hv _ ht ht' _ hy => ⟨hs.unique hv ht ht' hy, hs.unique_velocity hv ht ht' hy⟩

theorem ordinary {s : ℝ} (hs : 0 < s) :
    (∀ t ∈ Ico 0 w.endTime, Sobolev.ordinarySq (1 + s) (w.wave t) +
      Sobolev.ordinarySq s (velocity w.wave t) ≠ ⊤) ∧
    Tendsto (fun t => Sobolev.pairNorm s (w.wave t) (velocity w.wave t))
      (𝓝[<] w.endTime) atTop := by
  obtain ⟨c, hc, he⟩ := w.wave_escape
  exact ⟨fun _ ht => w.modes.ordinary_finite ht s,
    w.modes.ordinary_norm_tendsto w.positive hc he hs⟩

theorem gevrey_at {s r : ℝ}
    (h : Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) * P.A n ^ 2))
    {t : ℝ} (ht : t ∈ Ico 0 w.endTime) :
    GevreyData s r (w.wave t) (velocity w.wave t) := by
  have ht' := Rescale.time_mem P.hβ.1 ht
  obtain ⟨F, hF⟩ := w.passive _ ht'
  refine (Terminal.Approximation.weighted_outside_packet
    (W := fun n => Real.exp (2*r*freq n ^ (1/s:ℝ))) F (√β) β
    (fun _ => (Real.exp_pos _).le) h (hF _ (right_mem_Icc.mpr ht'.1))).congr ?_
  intro n
  rw [← mul_pow, wave, w.modes.coeff_x ht, w.modes.coeff_v ht]
  rfl

theorem gevrey {s r : ℝ}
    (h : Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) * P.A n ^ 2)) :
    GevreyData s r (w.wave 0) w.initVelocity := by
  have h₀ : (0 : ℝ) ∈ Ico 0 w.endTime := ⟨le_rfl, w.positive⟩
  have hv : velocity w.wave 0 = w.initVelocity := w.modes.velocity_eq h₀
  rw [← hv]
  exact w.gevrey_at h h₀

private theorem rapid_terminal (P : Approximation β E) {p : ℕ → ℝ}
    (hp : ∀ n, |p n| ≤ P.A n) (c : ℝ) : RapidOn 1 (fun _ n => p n / c) := by
  intro τ _ k
  refine ⟨_, (P.rapid k).div_const |c|, fun _ _ n => ?_⟩
  rw [abs_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hp n)
    (pow_nonneg (freq_pos n).le _)) (abs_nonneg _)

private theorem zero_mem_unit : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩

private theorem rapid_p : RapidOn 1 (fun _ n => w.p n / √β) :=
  rapid_terminal P (fun n => (w.terminal n).1) _

private theorem rapid_q : RapidOn 1 (fun _ n => w.q n / β) :=
  rapid_terminal P (fun n => (w.terminal n).2) _

theorem gevrey_profile {s r : ℝ}
    (h : Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) * P.A n ^ 2)) :
    GevreyData s r w.profile w.speed := by
  refine (Terminal.Approximation.weighted_outside_packet
    (x := w.p) (v := w.q) (W := fun n => Real.exp (2*r*freq n ^ (1/s:ℝ))) ∅ (√β) β
    (fun _ => (Real.exp_pos _).le) h (fun n _ => w.terminal n)).congr ?_
  intro n
  rw [← mul_pow, profile, speed, freq_mul_coeff_displacement (w.rapid_p.summable zero_mem_unit),
    coeff_sineSeries (w.rapid_q.summable zero_mem_unit)]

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


theorem profile_domains (s : ℝ) : InDomain s w.profile ∧ InDomain s w.speed := by
  rw [speed, sine_as_displacement]
  exact ⟨terminal_domains w.rapid_p s, terminal_domains w.rapid_q.mul_freq s⟩

/-- Fourier coordinates of the normalized terminal vector. -/
def trace : EnergySeq × EnergySeq :=
  Trace.normalized P.hβ.1 w.p_sq.hasSum w.q_sq.hasSum

theorem trace_energy : Trace.energy w.trace = Escape.phaseEnergy β w.p w.q / β ^ 2 := by
  obtain ⟨hp, hq⟩ := Rescale.terminal_sums P.hβ.1 w.p_sq.hasSum w.q_sq.hasSum
  rw [Trace.energy_eq]
  change Rescale.traceEnergy (fun n => w.p n / √β) (fun n => w.q n / β) = _
  rw [Rescale.traceEnergy, hp.tsum_eq, hq.tsum_eq, Escape.phaseEnergy]
  have hb := P.hβ.1
  field_simp

theorem profile_energy :
    (∫ y in Ioo 0 Real.pi, w.speed y ^ 2) + strain w.profile + strain w.profile ^ 2 / 2 =
      Trace.energy w.trace := by
  rw [Trace.energy_eq, profile, speed]
  change _ = Rescale.traceEnergy (fun n => w.p n / √β) (fun n => w.q n / β)
  rw [Rescale.traceEnergy, (hasSum_strain_displacement
    (w.rapid_p.summable zero_mem_unit)).tsum_eq, (hasSum_sineSeries_sq
    (w.rapid_q.summable zero_mem_unit)).tsum_eq]

theorem energy_gap {t : ℝ} (ht : t ∈ Ico 0 w.endTime) :
    doubledEnergy w.wave t - Trace.energy w.trace =
    (E - Escape.phaseEnergy β w.p w.q) / β ^ 2 := by
  rw [w.wave_energy ht, w.trace_energy, sub_div]

local notation "hdom" => w.breakdown.smooth.energy_domains

theorem weak_coordinates :
    Tendsto (fun t => toWeakSpace ℝ _ (energyPath w.wave w.endTime hdom t))
      (𝓝[<] w.endTime) (𝓝 (toWeakSpace ℝ _ w.trace)) := by
  have hlim := Rescale.limits P.hβ.1 w.lim_x w.lim_v
  have hevent : ∀ᶠ t in 𝓝[<] w.endTime, t ∈ Ico 0 w.endTime :=
    Ico_mem_nhdsLT w.positive
  refine Trace.weak_of_energy (H := E / β ^ 2) ?_ ?_ ?_
  · filter_upwards [hevent] with t ht
    exact (Trace.energy_path w.modes hdom ht).trans (w.wave_energy ht)
  · intro n
    refine (hlim n).1.congr' ?_
    filter_upwards [hevent] with t ht
    rw [energyPath_fst hdom ht, wave, w.modes.coeff_x ht]
  · intro n
    refine (hlim n).2.congr' ?_
    filter_upwards [hevent] with t ht
    rw [energyPath_snd hdom ht, wave, w.modes.coeff_v ht]

theorem weak_profile :
    ∃ (hf : InDomain (1 / 2) w.profile) (hg : InDomain 0 w.speed),
      Tendsto (fun t => toWeakSpace ℝ _ (Trace.view
        (Dirichlet.physicalPath w.wave w.endTime hdom t)))
        (𝓝[<] w.endTime)
        (𝓝 (toWeakSpace ℝ _ ((hf.1.toLp _, Dirichlet.applyPower _ _ hf), hg.1.toLp _))) := by
  have hf := (w.profile_domains (1 / 2)).1
  have hg := (w.profile_domains 0).2
  refine ⟨hf, hg, ?_⟩
  let z : Dirichlet.EnergySpace :=
    (⟨(hf.1.toLp _, Dirichlet.applyPower _ _ hf), Dirichlet.applyPower_spec hf⟩, hg.1.toLp _)
  have hz : Dirichlet.coordinates z = w.trace := by
    rw [Dirichlet.coordinates_apply]
    refine Prod.ext (lp.ext <| funext fun n => ?_) (lp.ext <| funext fun n => ?_)
    · exact ((Dirichlet.power_iff_repr hf.1).mp (Dirichlet.applyPower_spec hf) n).trans
        ((mode_half _ _).trans (freq_mul_coeff_displacement
          (w.rapid_p.summable zero_mem_unit) n))
    · exact (sineBasis_repr_toLp hg.1 n).trans (coeff_sineSeries
        (w.rapid_q.summable zero_mem_unit) n)
  have hw := w.weak_coordinates
  rw [← hz] at hw
  have hlim := (WeakSpace.map Trace.synthesize).continuous.continuousAt.tendsto.comp hw
  change Tendsto (fun t => toWeakSpace ℝ _
    (Trace.synthesize (energyPath w.wave w.endTime hdom t)))
    (𝓝[<] w.endTime) (𝓝 (toWeakSpace ℝ _
      (Trace.view (Dirichlet.coordinates.symm (Dirichlet.coordinates z))))) at hlim
  simp only [Terminal.Approximation.view_path hdom, Dirichlet.coordinates.symm_apply_apply] at hlim
  exact hlim

theorem no_strong_graph_subsequence {ι : Type*} {k : Filter ι} [k.NeBot] {r : ι → ℝ}
    (hr : Tendsto r k (𝓝[<] w.endTime)) (z : Dirichlet.EnergySpace) :
    ¬ Tendsto (Dirichlet.physicalPath w.wave w.endTime hdom ∘ r) k (𝓝 z) := by
  intro hz
  have he := Dirichlet.coordinates.continuous.continuousAt.tendsto.comp hz
  rw [← Function.comp_assoc, Dirichlet.coordinates_physicalPath hdom] at he
  have hD := div_pos (sub_pos.mpr (w.phase_bound.trans_lt (half_lt_self P.hE.1)))
    (sq_pos_of_pos P.hβ.1)
  refine Trace.no_strong_of_gap w.weak_coordinates ?_ hD hr _ he
  filter_upwards [Ico_mem_nhdsLT w.positive] with t ht
  exact (congrArg (· - Trace.energy w.trace) (Trace.energy_path w.modes hdom ht)).trans
    (w.energy_gap ht)

/-- Weak convergence of the wave to the smooth profiles and loss of at least
half of its doubled energy hold on the same full left filter. -/
theorem terminal_profile : Profile β E w.endTime w.wave w.profile w.speed hdom := by
  refine ⟨⟨w.rapid_p.smooth_displacement zero_mem_unit,
    w.rapid_q.smooth_sineSeries zero_mem_unit⟩, ?_, w.profile_domains, ?_, w.weak_profile,
    fun _ ht => w.wave_energy ht, ⟨div_pos (half_pos P.hE.1) (sq_pos_of_pos P.hβ.1), ?_⟩,
    fun _ hr => w.no_strong_graph_subsequence hr⟩
  · rw [profile, speed, sine_as_displacement]
    exact ⟨displacement_zero _, displacement_pi _, displacement_zero _, displacement_pi _⟩
  · intro n
    have hm : ∀ᶠ t in 𝓝[<] w.endTime, t ∈ Ico 0 w.endTime := Ico_mem_nhdsLT w.positive
    obtain ⟨hx, hv⟩ := Rescale.limits P.hβ.1 w.lim_x w.lim_v n
    rw [profile, speed, freq_mul_coeff_displacement (w.rapid_p.summable zero_mem_unit),
      coeff_sineSeries (w.rapid_q.summable zero_mem_unit)]
    exact ⟨hx.congr' (hm.mono fun _ ht => (w.modes.coeff_x ht n).symm),
      hv.congr' (hm.mono fun _ ht => (w.modes.coeff_v ht n).symm)⟩
  · intro t ht
    rw [w.profile_energy, w.energy_gap ht]
    exact div_le_div_of_nonneg_right (by linarith [w.phase_bound]) (sq_nonneg _)

end Trajectory

/-- A radius may depend on the Gevrey order. The extraction itself is performed
before choosing either quantity. -/
theorem g2_of_radii (P : Approximation β E)
    (h : ∀ s : ℝ, 1 < s → ∃ r : ℝ, 0 < r ∧
      Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) * P.A n ^ 2)) : G2 := by
  obtain ⟨w⟩ := P.extract
  refine ⟨w.endTime, w.wave 0, w.initVelocity, w.wave, w.breakdown, fun s hs => ?_⟩
  obtain ⟨r, hr, hsum⟩ := h s hs
  exact ⟨r, hr, w.gevrey hsum⟩

theorem g2 (P : Approximation β E)
    (h : ∀ s : ℝ, 1 < s → ∀ r : ℝ,
      Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) * P.A n ^ 2)) : G2 :=
  P.g2_of_radii (fun s hs => ⟨1, zero_lt_one, h s hs 1⟩)

theorem strengthened (P : Approximation β E)
    (h : ∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r →
      Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) * P.A n ^ 2)) :
    Strengthened β E := by
  obtain ⟨w⟩ := P.extract
  refine ⟨w.endTime, w.wave 0, w.initVelocity, w.wave, w.breakdown, w.profile, w.speed,
    w.terminal_profile, ?_, fun _ hs => w.ordinary hs⟩
  intro s hs r hr
  have hsum := h s hs r hr
  exact ⟨w.gevrey hsum, fun _ ht => w.gevrey_at hsum ht, w.gevrey_profile hsum⟩

#print axioms Trajectory.breakdown
#print axioms Trajectory.terminal_profile
#print axioms strengthened
#print axioms g2

end Approximation

end Kirchhoff.FixedTerminal
