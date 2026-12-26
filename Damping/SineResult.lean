module

public import Damping.SineTrace
public import Damping.SineEnergy
public import Damping.SineLift
public import Damping.SineBounds
public import Weights.Statement

@[expose] public section

/-!
# Weighted conclusions in physical variables

The absence of an energy trace follows from escape of packets, separately
from divergence of the higher norms.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff
open scoped Topology

namespace Damping.String

variable {x u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ φ : ℝ → ℝ} {T c G : ℝ}

/-- Physical statement of the singular branch for the string. -/
def PhysicalBreakdown (γ φ : ℝ → ℝ) : Prop :=
  ∃ (T : ℝ) (f g : ℝ → ℝ) (w : ℝ → ℝ → ℝ),
    0 < T ∧ Weights.AllData φ f g ∧ Classical γ w T f g ∧
    (∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q →
      InDomain q (w t) ∧ InDomain q (velocity w t)) ∧
    (∀ t ∈ Ico 0 T, Summable (fun n => γ (freq n) * coeff (velocity w t) n ^ 2) ∧
      IntervalIntegrable (power γ w) volume 0 t ∧
      doubledEnergy w t + 4 * (∫ s in (0 : ℝ)..t, power γ w s) = doubledEnergy w 0) ∧
    ∀ b : ℝ, 0 < b →
      Tendsto (fun t => normSq (1/2 + b) (w t) + normSq b (velocity w t)) (𝓝[<] T) atTop

theorem Solves.physical (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hw : AllWeights φ u₀ v₀) (hbl : Blowup T u v) : PhysicalBreakdown γ φ := by
  have hwave := hs.classical_of_rapid ha hb hG hg
  have hi : velocity (wave u) 0 = wave v 0 := hs.velocity_eq ha hb hs.2.2.start
  rw [← hs.wave_initial.1, ← hs.wave_initial.2, ← hi] at hwave
  exact ⟨T, wave u 0, velocity (wave u) 0, wave u, hbl.1,
    hs.initial_estimates ha hb hw, hwave,
    fun _ ht q _ => hs.all_domains ha hb ht q,
    fun _ ht => ⟨hs.power_summable ha hb hG hg ht, hs.energy_balance ha hb hG hg ht⟩,
    (hs.blowup_iff ha hb).mp hbl⟩

theorem Counterexample.physical (h : Counterexample γ φ) (hγ : RegularDamping γ) (hφ : Weight φ) :
    PhysicalBreakdown γ φ := by
  obtain ⟨u₀, v₀, T, u, v, hw, hs, _, hbl⟩ := h
  obtain ⟨G, hG, hg⟩ := damping_bound_of_regular hγ
  have h₀ (n : ℕ) := hγ.2.1 n (Nat.cast_nonneg _)
  have hu : SmoothData u₀ := fun q hq => (Sparse.smooth_of_data hφ.2 hw q hq.le).1
  have hv : SmoothData v₀ := fun q hq => (Sparse.smooth_of_data hφ.2 hw q hq.le).2
  obtain ⟨ha, hb⟩ := hs.rapid h₀ hu hv hs.stiffness_control
  exact hs.physical ha hb hG hg hw hbl

/-- In the zero damping specialization the loss vanishes identically. -/
theorem Solves.breakdown_of_trace (hs : Solves (fun _ => 0) (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hw : AllWeights φ u₀ v₀) (hbl : Blowup T u v)
    (hne : NoStrongTrace (wave u) T) :
    Weights.Breakdown φ := by
  have hg : ∀ n, |(0 : ℝ)| ≤ 0 * freq n := by simp
  have hwave := hs.classical_of_rapid ha hb le_rfl hg
  have hi : velocity (wave u) 0 = wave v 0 := hs.velocity_eq ha hb hs.2.2.start
  rw [← hs.wave_initial.1, ← hs.wave_initial.2, ← hi] at hwave
  refine ⟨T, wave u 0, velocity (wave u) 0, wave u, hbl.1,
    hs.initial_estimates ha hb hw, hwave.undamped,
    fun _ ht q _ => hs.all_domains ha hb ht q, ?_, hne, (hs.blowup_iff ha hb).mp hbl⟩
  intro t ht
  simpa [power] using (hs.energy_balance ha hb le_rfl hg ht).2

theorem Solves.breakdown_of_escape (hs : Solves (fun _ => 0) (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hw : AllWeights φ u₀ v₀) (hc : 0 < c)
    (he : Escape.Escapes (𝓝[<] T) (fun s n => freq n * positiveModes u s n)
      (positiveModes v) c) :
    Weights.Breakdown φ := by
  obtain ⟨hne, hbl⟩ := hs.terminal_of_escape ha hb hc he
  exact hs.breakdown_of_trace ha hb hw hbl hne

/-- The dummy mode can be inserted after proving the estimate in positive
indices. The weight is only evaluated above its actual lower endpoint. -/
theorem allWeights_of_positive
    (hw : ∀ Θ q : ℝ, 0 < Θ → 0 < q → Summable (fun n =>
      Real.exp (Θ * φ (freq n)) * freq n ^ q * ((x 0 n / freq n)^2 + v 0 n ^ 2))) :
    AllWeights φ (unweight x 0) (slots v 0) := by
  intro Θ hΘ q hq
  apply (summable_nat_add_iff 1).mp
  simpa only [unweight_succ, slots_succ, freq_cast] using hw Θ q hΘ hq

/-- The wave and the spectral solution are obtained from the same family. -/
theorem counterexample_of_weighted_modes (hT : 0 < T) (hx : RapidOn T x) (hv : RapidOn T v)
    (dx : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => x s n) (freq n * v t n) (Ici 0) t)
    (dv : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => v s n)
      (-(freq n * (1 + modalStrain x t)) * x t n - 2 * γ (freq n) * v t n) (Ici 0) t)
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hw : AllWeights φ (unweight x 0) (slots v 0))
    (hc : 0 < c) (he : Escape.Escapes (𝓝[<] T) x v c) :
    Counterexample γ φ ∧ PhysicalBreakdown γ φ ∧ NoStrongTrace (wave (unweight x)) T := by
  have hs := solves_of_weighted_modes hT hx hv dx dv
  have ha : RapidOn T (positiveModes (unweight x)) := hx.div_freq
  have hb : RapidOn T (positiveModes (slots v)) := hv
  obtain ⟨hne, hbl⟩ := hs.terminal_of_escape ha hb hc
    (he.congr (Eventually.of_forall (freq_mul_unweight x)) (Eventually.of_forall fun _ _ => rfl))
  exact ⟨⟨_, _, T, _, _, hw, hs, hs.smooth_of_rapid ha hb hG hg, hbl⟩,
    hs.physical ha hb hG hg hw hbl, hne⟩

theorem breakdown_of_weighted_modes (hT : 0 < T) (hx : RapidOn T x) (hv : RapidOn T v)
    (dx : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => x s n) (freq n * v t n) (Ici 0) t)
    (dv : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => v s n)
      (-(freq n * (1 + modalStrain x t)) * x t n) (Ici 0) t)
    (hw : AllWeights φ (unweight x 0) (slots v 0))
    (hc : 0 < c) (he : Escape.Escapes (𝓝[<] T) x v c) : Weights.Breakdown φ := by
  have hs := solves_of_weighted_modes (γ := fun _ => 0) hT hx hv dx (by simpa using dv)
  exact hs.breakdown_of_escape hx.div_freq hv hw hc
    (he.congr (Eventually.of_forall (freq_mul_unweight x)) (Eventually.of_forall fun _ _ => rfl))

end Damping.String
