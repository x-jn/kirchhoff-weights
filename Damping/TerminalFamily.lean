module

public import Damping.TerminalFamilyBounds
public import Damping.TerminalFamilyFourier
public import Damping.TerminalStrong

@[expose] public section

/-!
# Blow-up for a fixed family of admissible waits

The estimates on the finite chains pass through a single extraction.
Frequencies are positive integers. Integrating the actual solution
and its velocity against the sine basis gives the coefficients.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Unified.Stage Damping.String Set MeasureTheory Filter
open scoped Topology

/-- The statements in physical space, in sine coordinates and in real
`L²(0,π)` use the same field. Both frequency tests concern its data. -/
structure FamilySolution (ω : Label → ℕ) (R a L A μ C : ℝ) (H : ℕ → ℝ)
    (g : ℝ → ℝ) (T c : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  data : FrequencyData ω R a L A μ C H (u 0) (velocity u 0)
  physical : PhysicalSingularity g (fun _ => 0) T c u
  modal : ∃ X Y : ℝ → ℕ → ℝ,
    (∀ t ∈ Ico 0 T, sineCoefficient (u t) = X t ∧ sineCoefficient (velocity u t) = Y t) ∧
    Solves g (Ico 0 T) (sineCoefficient (u 0)) (sineCoefficient (velocity u 0)) X Y ∧
    SmoothRealization T X Y ∧ Blowup T X Y
  operator : ∃ U V W D : OperatorPath,
    StrongWave g u T U V W D ∧ ¬ Dirichlet.HasGraphTrace T U V ∧
    ∀ q : ℝ, 0 < q →
      Tendsto (fun t => ‖U t (1/2+q)‖ ^ 2 + ‖V t q‖ ^ 2) (𝓝[<] T) atTop

variable {β E R a L A μ C θ : ℝ} {g : ℝ → ℝ} {V S H : ℝ → ℕ → ℝ}
    {Q : Approximation β E g} {e : Label → ℕ}

namespace Approximation.Trajectory

/-- Every limit selected by the compactness argument has the asserted data. -/
theorem family_solution (Z : Q.Trajectory) (w : WaitFamily a A θ g V S H)
    (hs : Schedule a R (V R) (S R) (H R)) (hμ : 0 < μ) (hC : 0 ≤ C)
    (h : Q.LabelBound e R a L A μ C (H R)) :
    FamilySolution (fun i => e i + 1) R a L A μ ((2/β)*C) (H R)
      g Z.time ((E/2)/β) Z.field := by
  obtain ⟨G,hG,hg⟩ := w.damping_bound (h.cap_pos hs)
  have hg₀ (n : ℕ) : 0 ≤ g (freq n) := w.nonneg _ (freq_pos _).le
  have hm := h.moments_zero hs hμ hC
  have hp := Z.strong hG hg hg₀ hm
  refine ⟨Z.frequency_data h hC,hp.physical,?_,?_⟩
  · obtain ⟨hsol,hsmooth,hblow,_⟩ := Z.singularity hG hg hg₀ hm
    refine ⟨unweight Z.displacement,slots Z.speed,fun _ ht => Z.fourier ht,?_,hsmooth,hblow⟩
    obtain ⟨hu,hv⟩ := Z.fourier (left_mem_Ico.mpr Z.time_pos)
    rw [hu,hv]
    exact hsol
  obtain ⟨U,Y,W,D,_,hsw,_,_,_,htr,hdiv⟩ := hp.operator
  exact ⟨U,Y,W,D,hsw,htr,hdiv⟩

/-- The length and loss bounds of the finite chains pass to the same
field, with the physical time and energy normalization factors. -/
theorem family_cost (Z : Q.Trajectory) {ω : Label → ℕ} {h : ℕ → ℝ} {b δ : ℝ}
    (hu : FamilySolution ω R a L A μ C h g Z.time ((E/2)/β) Z.field)
    (hfinish : ∀ N, Q.finish N ≤ b)
    (hcost : ∀ N : ℕ, 0 < N → ∀ s ∈ Icc 0 (Q.finish N),
      E - δ ≤ modalEnergy β (Q.X N) (Q.V N) s) :
    Z.time ≤ √β * b ∧ doubledEnergy Z.field 0 = E / β^2 ∧
    (∀ t ∈ Ico 0 Z.time, E / β^2 - δ / β^2 ≤ doubledEnergy Z.field t) ∧
    4 * (∫ t in Ico 0 Z.time, spatialPower g Z.field t) ≤ δ / β^2 := by
  have hT : Z.T ≤ b := le_of_tendsto Z.ends (Eventually.of_forall fun N => hfinish (Z.φ N))
  have hk := (eventually_gt_atTop (0 : ℕ)).mono hcost
  exact ⟨mul_le_mul_of_nonneg_left hT (Real.sqrt_nonneg _),Z.energy_initial,
    fun _ ht => Z.retained_of_cost hk ht,Z.total_loss_le hk hu.physical⟩

end Approximation.Trajectory

/-- The constant is uniform over all sufficiently large real scales.
The threshold for the scale is chosen after the waiting family. -/
theorem family_blowup (w : WaitFamily a A θ g V S H) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hb : ∀ᶠ R : ℝ in atTop, ∃ (Q : Approximation β E g) (e : Label → ℕ),
      Q.LabelBound e R a L A μ C (H R)) :
    ∀ᶠ R : ℝ in atTop, ∃ (ω : Label → ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ),
      FamilySolution ω R a L A μ ((2/β)*C) (H R) g T ((E/2)/β) u := by
  filter_upwards [w.schedules,hb] with R hs h
  obtain ⟨Q,e,he⟩ := h
  obtain ⟨Z⟩ := Q.extract
  exact ⟨_,_,_,Z.family_solution w hs hμ hC he⟩

end Damping.Terminal
