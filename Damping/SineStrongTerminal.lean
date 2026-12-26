module

public import Damping.SineTerminal
public import Damping.SineOperator
public import Damping.SineDissipation
public import Damping.SineMixed

@[expose] public section

/-!
# Finite-time breakdown in the graph of the real Dirichlet operator

The vectors in the terminal conditions lie in real L²(0,π). The loss
is the square norm of the half multiplier applied to the time derivative.
The power paths are the same paths as in the strong equation.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff
open scoped Topology

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ φ : ℝ → ℝ} {T t G c : ℝ}
  {w : ℝ → ℝ → ℝ} {U V W D : OperatorPath}

theorem StrongWave.terminal (hs : StrongWave γ w T U V W D)
    (h : PhysicalSingularity γ φ T c w) :
    ¬ Dirichlet.HasGraphTrace T U V ∧
      ∀ b : ℝ, 0 < b →
        Tendsto (fun r => ‖U r (1/2+b)‖ ^ 2 + ‖V r b‖ ^ 2) (𝓝[<] T) atTop := by
  have hp : ∀ r ∈ Ico 0 T, Dirichlet.PowerFamily (w r) (U r) ∧
      Dirichlet.PowerFamily (velocity w r) (V r) :=
    fun _ hr => ⟨(hs.powers _ hr).1, (hs.powers _ hr).2.1⟩
  exact ⟨(Dirichlet.noStrongTrace_iff_noGraphTrace h.time_pos hp).mp h.noTrace,
    fun b hb => (Dirichlet.divergence_iff h.time_pos hp hb).mp (h.blowup b hb)⟩

/-- L is the full sequence of powers of the half damping of the actual velocity. -/
def halfPath (γ : ℝ → ℝ) (v : ℝ → ℕ → ℝ) : OperatorPath :=
  powerPath (dampingModes (fun z => Real.sqrt (γ z)) (positiveModes v))

theorem Solves.loss_path (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (ht : t ∈ Ico 0 T) :
    Dirichlet.PowerFamily
      (dampedVelocity (fun z => Real.sqrt (γ z)) (velocity (wave u) t)) (halfPath γ v t) ∧
    spatialPower γ (wave u) t = ‖halfPath γ v t 0‖ ^ 2 ∧
    ∀ q n, sineBasis.repr (halfPath γ v t q) n =
      Real.sqrt (γ (freq n)) * sineBasis.repr (powerPath (positiveModes v) t q) n := by
  have hd : RapidOn T (dampingModes (fun z => Real.sqrt (γ z)) (positiveModes v)) :=
    rapid_damping (γ := fun z => Real.sqrt (γ z)) hb
      (add_nonneg zero_le_one hG) (sqrt_damping_bound hg hγ)
  have h := powerPath_family hd ht
  unfold spatialPower halfPath
  rw [hs.multiplier_eq ha hb ht]
  refine ⟨h, h.integral_sq, ?_⟩
  intro q n
  rw [powerPath_coeff hd ht, powerPath_coeff hb ht, dampingModes, mul_left_comm]

/-- The same U,V,W,D,L serve for all real powers, all preterminal times and
every terminal test. The constant in the full dissipation bound depends on
the damping growth bound and the initial energy only. -/
theorem Solves.strong_singularity (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hγ : ∀ n : ℕ, 0 ≤ γ n)
    (hG : 0 ≤ G) (hg : ∀ n : ℕ, γ n ≤ G * (1 + (n : ℝ)))
    (hw : AllWeights φ u₀ v₀)
    (hc : 0 < c) (he : Escape.Escapes (𝓝[<] T)
      (fun s n => freq n * positiveModes u s n) (positiveModes v) c) :
    PhysicalSingularity γ φ T c (wave u) ∧ MixedExpansion T u ∧ MixedExpansion T v ∧
    ∃ U V W D L : OperatorPath, StrongWave γ (wave u) T U V W D ∧
      (∀ t ∈ Ico 0 T, Dirichlet.PowerFamily
          (dampedVelocity (fun z => Real.sqrt (γ z)) (velocity (wave u) t)) (L t) ∧
        (∀ q n, sineBasis.repr (L t q) n =
          Real.sqrt (γ (freq n)) * sineBasis.repr (V t q) n) ∧
        Dirichlet.energy (U t) (V t) + 4 * (∫ s in (0 : ℝ)..t, ‖L s 0‖ ^ 2) =
          Dirichlet.energy (U 0) (V 0)) ∧
      IntegrableOn (fun r => ‖L r 0‖ ^ 2) (Ico 0 T) ∧
      (∃ E ≥ c, 0 < E ∧ Tendsto (fun r => Dirichlet.energy (U r) (V r)) (𝓝[<] T) (𝓝 E) ∧
        E + 4 * (∫ s in Ico 0 T, ‖L s 0‖ ^ 2) = Dirichlet.energy (U 0) (V 0)) ∧
      (let A := Dirichlet.energy (U 0) (V 0)
       IntegrableOn (fullPower γ (wave u)) (Ico 0 T) ∧
       (∫ r in Ico 0 T, fullPower γ (wave u) r) ≤
         (3 + 4 * (2 * G) ^ 2) * (A / 4) + 4 * (2 * G * (A + A))) ∧
      ¬ Dirichlet.HasGraphTrace T U V ∧
      ∀ b : ℝ, 0 < b →
        Tendsto (fun r => ‖U r (1/2+b)‖ ^ 2 + ‖V r b‖ ^ 2) (𝓝[<] T) atTop := by
  have hpos (n : ℕ) : 0 ≤ γ (freq n) := by simpa only [freq_cast] using hγ (n+1)
  have hG' : 0 ≤ 2 * G := by positivity
  have hg' := damping_bound hγ hG hg
  have h := hs.singularity ha hb hG' hg' hpos hw hc he
  have hm := hs.mixed ha hb hG' hg'
  have H := hs.strong_wave ha hb hG' hg'
  have hp : EqOn (spatialPower γ (wave u)) (fun r => ‖halfPath γ v r 0‖ ^ 2) (Ico 0 T) :=
    fun _ hr => (hs.loss_path ha hb hG' hg' hpos hr).2.1
  obtain ⟨hi, E, hE, hE', ht, hb'⟩ := h.lifetime
  refine ⟨h, hm.1, hm.2, _, _, _, _, halfPath γ v, H, ?_, hi.congr_fun hp measurableSet_Ico,
    ⟨E, hE, hE', ?_, ?_⟩, ?_, H.terminal h⟩
  · intro r hr
    obtain ⟨hl, -, hd⟩ := hs.loss_path ha hb hG' hg' hpos hr
    refine ⟨hl, hd, ?_⟩
    have heq := hp.mono (show uIcc 0 r ⊆ Ico 0 T by
      rw [uIcc_of_le hr.1]
      exact fun _ hs' => ⟨hs'.1, hs'.2.trans_lt hr.2⟩)
    rw [← H.energy r hr, ← H.energy 0 hs.2.2.start, ← intervalIntegral.integral_congr heq]
    exact (h.loss r hr).2.2.2.2.2
  · apply ht.congr'
    filter_upwards [Ico_mem_nhdsLT h.time_pos] with r hr using H.energy r hr
  · rw [← H.energy 0 hs.2.2.start, ← setIntegral_congr_fun measurableSet_Ico hp]
    exact hb'
  · rw [← H.energy 0 hs.2.2.start]
    exact hs.full_dissipation ha hb hγ hG hg

end Damping.String
