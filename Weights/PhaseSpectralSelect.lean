module

public import Weights.PhaseSpectralPoint
public import Damping.SpectralReadings

@[expose] public section

/-!
# Selection after spatial dilation

One quarter of a frequency unit suffices for the centres. The scalar
shooting construction is evaluated only there. The spectral radii
are free parameters, since every packet has a point mass law.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Damping.Clusters Damping.Spectral
open MeasureTheory Set Filter

variable {Y B : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] {A : B →ₗ.[ℝ] B}
    {U : B ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ φ : ℝ → ℝ}
    {p k K : ℕ} [NeZero p] {z : Param p} {a f g lo hi M L : ℝ}
    {σ : Type*} {F : Cascade.PassiveRoute.Family σ}

def Covered (A : B →ₗ.[ℝ] B) : Prop :=
  ∃ D > (0:ℝ), ∀ t : ℝ, D ≤ t → ∃ x ∈ eigenfrequencies A, |x-t| ≤ 1/4

theorem select (hU : Represents A U ω) (hγ : Damping.RegularDamping γ)
    (hcover : Covered A) (hw : Select.WindowBounds γ φ a f g lo hi M L k)
    (hz : Chosen F a f g lo hi K z) :
    ∀ᶠ R : ℝ in atTop, ∃ c : Label → ℝ,
      (∀ i, c i ∈ eigenfrequencies A ∧ |c i - R * Ω a f g (factors z) i| ≤ 1/4) ∧
      ∀ r : Label → ℝ, ∃ N : Narrow Label U ω γ c r, Atoms N ∧ N.Readings φ a R M L k := by
  obtain ⟨D,_,hs⟩ := hcover
  filter_upwards [hw (1/4),Damping.Sparse.separated_targets hz (max D 3) 3] with R hR hp
  choose c hc hclose using fun i => hs (R * Ω a f g (factors z) i)
    ((le_max_left _ _).trans (hp.1 i))
  have hc' (i) : 2 ≤ c i := by
    linarith only [(abs_le.mp (hclose i)).1,(le_max_right _ _).trans (hp.1 i)]
  refine ⟨c,fun i => ⟨hc i,hclose i⟩,?_⟩
  intro r
  have hnear (i) {x : ℝ} (hx : x ∈ phaseWindow γ (c i) (r i)) : |x - c i| ≤ 1 := by
    have ht := phaseWindow_bounds (r := r i) hγ (hc' i)
    exact (ht.2.2 _ hx _ ht.1).1.trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have hd : Pairwise (fun i j =>
      Disjoint (phaseWindow γ (c i) (r i)) (phaseWindow γ (c j) (r j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact (not_le.mpr (hp.2 i j hij)) (abs_le.mpr (by
      constructor <;> linarith only [abs_le.mp (hnear i hi),abs_le.mp (hnear j hj),
        abs_le.mp (hclose i),abs_le.mp (hclose j)]))
  obtain ⟨N,hN⟩ := narrow hU hγ hc hc' hd
  exact ⟨N,hN,fun d hd' => hR.2 p _ hz.box_mem c d hclose (fun i => hnear i (hd' i))⟩

end Kirchhoff.Weights.Phase.Atomic
