module

public import Damping.SpectralActive
public import Damping.SpectralConstruction
public import Unified.FactorsSchedule

@[expose] public section

/-!
# Spectral cells for a prescribed family of waiting times

The cap, displacement bound and waiting family may be chosen before
the period and the array. The representative of each cell may be
chosen afterwards, independently in every window.
-/

noncomputable section
namespace Damping.Clusters
open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.Coupled Set Filter MeasureTheory
open Damping.Waits (freq)
open Kirchhoff.Unified.Select (WindowBounds ReadingBounds)

variable {p K k : ℕ} [NeZero p] {a f g lo hi R M L C₀ : ℝ} {σ : Type*}
    {F : Family σ} {z : Param p} {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ φ : ℝ → ℝ} {c r : Label → ℝ}

namespace Narrow

/-- All points of all windows satisfy the same profile bounds. -/
def Readings (N : Narrow Label U ω γ c r) (φ : ℝ → ℝ) (a R M L : ℝ) (k : ℕ) : Prop :=
  ∀ d : Label → ℝ, (∀ i, d i ∈ N.windows.cell i) → ReadingBounds γ φ a R M L k d

variable {N : Narrow Label U ω γ c r}

theorem Readings.high (h : N.Readings φ a R M L k) :
    ReadingBounds γ φ a R M L k N.windows.hi :=
  h N.windows.hi (fun i => right_mem_Icc.mpr (N.windows.ordered i))

theorem Readings.low (h : N.Readings φ a R M L k) :
    ReadingBounds γ φ a R M L k N.windows.lo :=
  h N.windows.lo (fun i => left_mem_Icc.mpr (N.windows.ordered i))

theorem Readings.cap (h : N.Readings φ a R M L k) (i : Label) :
    N.windows.hi i ≤ M * freq R a i.1 := (h.high.1 i).2.1

theorem Readings.active (h : N.Readings φ a R M L k) (m : ℕ) (i : Label)
    (hi : i ∈ activeAt m) :
    N.windows.hi i ≤ M * freq R a (m/4) := h.high.2.1 m i hi

theorem Readings.lower (h : N.Readings φ a R M L k) (i : Label) :
    freq R a i.1 ≤ L * N.windows.lo i := (h.low.1 i).2.2

end Narrow

variable [CompleteSpace E] {A : E →ₗ.[ℝ] E}

theorem select_prescribed_at (hU : Spectral.Represents A U ω) (hA : IsSelfAdjoint A)
    (hrel : ∃ D > (0:ℝ), ∀ t : ℝ, D ≤ t →
      ∃ x ∈ Kirchhoff.Weights.frequencySpectrum A, |x - t| ≤ C₀)
    (hγ : RegularDamping γ)
    (hw : WindowBounds γ φ a f g lo hi M L k) (hz : Chosen F a f g lo hi K z) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∃ c : Label → ℝ,
      (∀ i, c i ∈ Kirchhoff.Weights.frequencySpectrum A ∧
        |c i - R * Ω a f g (factors z) i| ≤ C₀) ∧
      ∀ r : Label → ℝ, ∃ N : Narrow Label U ω γ c r, N.Readings φ a R M L k := by
  obtain ⟨D,_,hs⟩ := hrel
  filter_upwards [hw C₀,Sparse.separated_targets hz (max D (C₀+2)) (2*C₀+2)] with R hR hp
  choose c hc hclose using fun i => hs (R * Ω a f g (factors z) i)
    ((le_max_left _ _).trans (hp.1 i))
  have hc' (i) : 2 ≤ c i := by
    linarith only [(abs_le.mp (hclose i)).1,(le_max_right _ _).trans (hp.1 i)]
  refine ⟨hR.1,c,fun i => ⟨hc i,hclose i⟩,?_⟩
  intro r
  have hnear (i) {x : ℝ} (hx : x ∈ phaseWindow γ (c i) (r i)) : |x - c i| ≤ 1 := by
    have ht := phaseWindow_bounds (r := r i) hγ (hc' i)
    exact (ht.2.2 _ hx _ ht.1).1.trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have hd : Pairwise (fun i j =>
      Disjoint (phaseWindow γ (c i) (r i)) (phaseWindow γ (c j) (r j))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    exact (not_le.mpr (hp.2 i j hij)) (abs_le.mpr (by
      constructor <;> linarith only [abs_le.mp (hnear i hi),abs_le.mp (hnear j hj),
        abs_le.mp (hclose i),abs_le.mp (hclose j)]))
  choose v hv hfix using fun i => hU.unit_window hA hγ (hc i) (Real.exp_pos (-(r i ^ 2)))
  refine ⟨⟨hc',hγ,hU.1,hd,v,hv,hfix⟩,fun d hd' => hR.2 p _ hz.box_mem c d hclose ?_⟩
  exact fun i => hnear i (hd' i)

theorem select_prescribed (hU : Spectral.Represents A U ω) (hA : IsSelfAdjoint A)
    (hrel : Kirchhoff.Weights.RelativelyDense (Kirchhoff.Weights.frequencySpectrum A))
    (hγ : RegularDamping γ)
    (hw : WindowBounds γ φ a f g lo hi M L k) (hz : Chosen F a f g lo hi K z) :
    ∃ C₀ > 0, ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∃ c : Label → ℝ,
      (∀ i, c i ∈ Kirchhoff.Weights.frequencySpectrum A ∧
        |c i - R * Ω a f g (factors z) i| ≤ C₀) ∧
      ∀ r : Label → ℝ, ∃ N : Narrow Label U ω γ c r, N.Readings φ a R M L k := by
  obtain ⟨C,hC,hcover⟩ := hrel
  exact ⟨C,hC,select_prescribed_at hU hA hcover hγ hw hz⟩

end Damping.Clusters
