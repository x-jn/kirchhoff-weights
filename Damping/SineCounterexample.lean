module

public import Damping.SineStrongTerminal

@[expose] public section

/-!
# Operator realization of a spectral string counterexample

A bare counterexample gives high-power divergence. Absence of a strong
trace has its own hypothesis in SineStrongTerminal. The extra conclusions
here are independent of the construction of the initial data.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff
open scoped Topology

namespace Damping.String

variable {γ φ : ℝ → ℝ} {T t q : ℝ} {w : ℝ → ℝ → ℝ} {U V W D : OperatorPath}

/-- The first power is the graph closure of the differential operator. -/
theorem StrongWave.dirichlet (h : StrongWave γ w T U V W D) (ht : t ∈ Ico 0 T) :
    (U t 0, U t 1) ∈ closure Dirichlet.classicalGraph := by
  rw [Dirichlet.closure_classicalGraph]
  exact (h.powers t ht).1.2 1 zero_le_one

/-- At t = 0 both derivatives are from the right. -/
theorem StrongWave.derivatives (h : StrongWave γ w T U V W D)
    (ht : t ∈ Ico 0 T) (hq : 0 ≤ q) :
    derivWithin (fun r => U r q) (Ici 0) t = V t q ∧
    derivWithin (derivWithin (fun r => U r q) (Ici 0)) (Ici 0) t = W t q := by
  have he (r : ℝ) (hr : r ∈ Ico 0 T) :
      derivWithin (fun s => U s q) (Ici 0) r = V r q :=
    (h.time r hr q hq).1.derivWithin (uniqueDiffOn_Ici 0 r hr.1)
  refine ⟨he t ht, HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Ici 0 t ht.1)⟩
  refine (h.time t ht q hq).2.congr_of_eventuallyEq_of_mem ?_ ht.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
    with r hr hrT using he r ⟨hr, hrT⟩

/-- The original string equation in L², without a free acceleration variable. -/
theorem StrongWave.equation_L2 (h : StrongWave γ w T U V W D) (ht : t ∈ Ico 0 T) :
    derivWithin (derivWithin (fun r => U r 0) (Ici 0)) (Ici 0) t +
      (2 : ℝ) • D t 0 + (1 + ‖U t (1/2)‖ ^ 2) • U t 1 = 0 := by
  rw [(h.derivatives ht le_rfl).2]
  simpa only [zero_add] using h.equation t ht 0 le_rfl

def StrongBreakdown (γ φ : ℝ → ℝ) : Prop :=
  ∃ (T : ℝ) (w : ℝ → ℝ → ℝ) (U V W D L : OperatorPath),
    0 < T ∧ Weights.AllData φ (w 0) (velocity w 0) ∧ Classical γ w T (w 0) (velocity w 0) ∧
    StrongWave γ w T U V W D ∧
    (∀ t ∈ Ico 0 T, Dirichlet.PowerFamily
        (dampedVelocity (fun z => Real.sqrt (γ z)) (velocity w t)) (L t) ∧
      (∀ q n, sineBasis.repr (L t q) n =
        Real.sqrt (γ (freq n)) * sineBasis.repr (V t q) n) ∧
      Dirichlet.energy (U t) (V t) + 4 * (∫ r in (0 : ℝ)..t, ‖L r 0‖ ^ 2) =
        Dirichlet.energy (U 0) (V 0)) ∧
    IntegrableOn (fun r => ‖L r 0‖ ^ 2) (Ico 0 T) ∧
    IntegrableOn (fullPower γ w) (Ico 0 T) ∧
    ∀ b : ℝ, 0 < b →
      Tendsto (fun r => ‖U r (1/2+b)‖ ^ 2 + ‖V r b‖ ^ 2) (𝓝[<] T) atTop

/-- Smooth spectral data give one physical field, its actual mixed
derivatives, the strong equation in every power domain, and the
finite-interval and lifetime energy bounds. -/
theorem Solves.strong_realization {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {G : ℝ}
    (hs : Solves γ (Ico 0 T) u₀ v₀ u v) (hγ : ∀ n : ℕ, 0 ≤ γ n)
    (hG : 0 ≤ G) (hg : ∀ n : ℕ, γ n ≤ G * (1 + (n : ℝ)))
    (hu : SmoothData u₀) (hv : SmoothData v₀) :
    Classical γ (wave u) T (sineSeries (fun n => u₀ (n+1))) (sineSeries (fun n => v₀ (n+1))) ∧
    MixedExpansion T u ∧ MixedExpansion T v ∧
    StrongWave γ (wave u) T (powerPath (positiveModes u)) (powerPath (positiveModes v))
      (powerPath (force γ (positiveModes u) (positiveModes v)))
      (powerPath (dampingModes γ (positiveModes v))) ∧
    (∀ r ∈ Ico 0 T, velocity (wave u) r = wave v r ∧
      HasDerivWithinAt (doubledEnergy (wave u)) (-4 * spatialPower γ (wave u) r) (Ici 0) r ∧
      IntervalIntegrable (spatialPower γ (wave u)) volume 0 r ∧
      doubledEnergy (wave u) r + 4 * (∫ s in (0 : ℝ)..r, spatialPower γ (wave u) s) =
        doubledEnergy (wave u) 0) ∧
    IntegrableOn (spatialPower γ (wave u)) (Ico 0 T) ∧
    IntegrableOn (fullPower γ (wave u)) (Ico 0 T) := by
  obtain ⟨ha, hb⟩ := hs.rapid hγ hu hv hs.stiffness_control
  have hpos (n : ℕ) : 0 ≤ γ (freq n) := by simpa only [freq_cast] using hγ (n+1)
  have hG' : 0 ≤ 2 * G := by positivity
  have hg' := damping_bound hγ hG hg
  have hm := hs.mixed ha hb hG' hg'
  have hi := (hs.lifetime_balance ha hb hG' hg' hpos).1
  refine ⟨hs.classical_of_rapid ha hb hG' hg', hm.1, hm.2, hs.strong_wave ha hb hG' hg',
    ?_, hi.congr_fun ?_ measurableSet_Ico, (hs.full_dissipation ha hb hγ hG hg).1⟩
  · intro r hr
    exact ⟨hs.velocity_eq ha hb hr, hs.spatial_energy_derivative ha hb hG' hg' hpos hr,
      hs.spatial_energy_balance ha hb hG' hg' hpos hr⟩
  · exact fun _ hr => (hs.spatialPower_eq ha hb hG' hg' hpos hr).2.symm

theorem Counterexample.strong (h : Counterexample γ φ) (hγ : RegularDamping γ) (hφ : Weight φ) :
    StrongBreakdown γ φ := by
  obtain ⟨u₀, v₀, T, u, v, hw, hs, _, hbl⟩ := h
  obtain ⟨hm, hn, θ, hθ, hq⟩ := hγ
  have h₀ (n : ℕ) := hn n (Nat.cast_nonneg _)
  have h₁ (n : ℕ) := Dini.damping_linear_bound hm hn hθ hq n (Nat.cast_nonneg _)
  have hG := add_nonneg zero_le_one (hn 1 zero_le_one)
  have hG' := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hG
  have hg := damping_bound h₀ hG h₁
  have hpos (n : ℕ) := hn (freq n) (freq_pos n).le
  have hu : SmoothData u₀ := fun q hq => (Sparse.smooth_of_data hφ.2 hw q hq.le).1
  have hv : SmoothData v₀ := fun q hq => (Sparse.smooth_of_data hφ.2 hw q hq.le).2
  obtain ⟨ha, hb⟩ := hs.rapid h₀ hu hv hs.stiffness_control
  have H := hs.strong_wave ha hb hG' hg
  have hwave := hs.classical_of_rapid ha hb hG' hg
  rw [← hs.wave_initial.1, ← hs.wave_initial.2, ← hs.velocity_eq ha hb hs.2.2.start] at hwave
  have hp : EqOn (spatialPower γ (wave u)) (fun r => ‖halfPath γ v r 0‖ ^ 2) (Ico 0 T) :=
    fun _ hr => (hs.loss_path ha hb hG' hg hpos hr).2.1
  have hi := (hs.lifetime_balance ha hb hG' hg hpos).1
  have hL : EqOn (power γ (wave u)) (fun r => ‖halfPath γ v r 0‖ ^ 2) (Ico 0 T) :=
    fun r hr => (hs.spatialPower_eq ha hb hG' hg hpos hr).2.symm.trans (hp hr)
  refine ⟨T, wave u, _, _, _, _, halfPath γ v, hbl.1, hs.initial_estimates ha hb hw, hwave,
    H, ?_, hi.congr_fun hL measurableSet_Ico, (hs.full_dissipation ha hb h₀ hG h₁).1, ?_⟩
  · intro r hr
    obtain ⟨hl, -, hd⟩ := hs.loss_path ha hb hG' hg hpos hr
    refine ⟨hl, hd, ?_⟩
    have heq := hp.mono (show uIcc 0 r ⊆ Ico 0 T by
      rw [uIcc_of_le hr.1]
      exact fun _ hs' => ⟨hs'.1, hs'.2.trans_lt hr.2⟩)
    rw [← H.energy r hr, ← H.energy 0 hs.2.2.start, ← intervalIntegral.integral_congr heq]
    exact (hs.spatial_energy_balance ha hb hG' hg hpos hr).2
  · intro b hb'
    exact (Dirichlet.divergence_iff hbl.1 (u := wave u)
      (fun r hr => ⟨(H.powers r hr).1, (H.powers r hr).2.1⟩) hb').mp
      ((hs.blowup_iff ha hb).mp hbl b hb')

end Damping.String
