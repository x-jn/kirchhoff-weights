module

public import Weights.ClusterExistence
public import Damping.UniquenessRecenter
public import Damping.UniquenessArcBounds
public import Damping.UniquenessAscoli

@[expose] public section

/-!
# Extraction from stopped finite packets

The label sets and the stopping times may vary with the index. The
compactness constants depend on a fixed parameter ball, the common
energy bound and an upper bound for the clock.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Weights Kirchhoff.Weights.Cluster Damping.SpectralTail
open scoped Topology

variable {ι Y H α : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r d : ι → ℝ}
  {β : ℝ} (F : Narrow ι U ω γ c r) (hβ : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))

variable {B S E : ℝ} (K : Finset ι)

def stopped (W : ℝ → partialCurves β γ d r K) (hS : 0 ≤ S) :
    ℝ → Curves (Balls β γ d r) :=
  fun t => pad K (W (projIcc 0 S hS t))

theorem stopped_eq (W : ℝ → partialCurves β γ d r K) (hS : 0 ≤ S)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    stopped K W hS t = pad K (W t) := by
  rw [stopped, projIcc_of_mem _ ht]

abbrev unitPhase (β : ℝ) (γ : ℝ → ℝ) (d r : ι → ℝ) (K : Finset ι) :=
  phase (centres β γ d K) (fun i => r i.val) 1

theorem motion_stopped {W : ℝ → partialCurves β γ d r K} (hS : 0 ≤ S)
    (hW : OnArc (F.truncatedLaw hβ hd K) β (unitPhase β γ d r K) W (Icc 0 S))
    {J : Set ℝ} (hJ : J ⊆ Icc 0 S) :
    F.Motion hβ hd J (fun s => mark (stopped K W hS s))
      (fun s => deviation (stopped K W hS s)) := by
  apply F.motion_mark
  let V := fun t => W (projIcc 0 S hS t)
  have hV : EqOn V W J := fun t ht => by
    unfold V
    rw [projIcc_of_mem _ (hJ ht)]
  exact F.motion_pad hβ hd K ((hW.mono hJ).congr hV)

theorem stopped_flat {W : ℝ → partialCurves β γ d r K} (hS : 0 ≤ S)
    (h₀ : ∀ i : K, ∃ z : Pair, ∀ q, W 0 i q = z) :
    ∀ i, ∃ z : Pair, ∀ q, stopped K W hS 0 i q = z := by
  rw [stopped_eq K W hS (left_mem_Icc.mpr hS)]
  intro i
  by_cases hi : i ∈ K
  · rw [pad_in K _ _ hi]
    exact h₀ ⟨i,hi⟩
  rw [pad_out K _ _ hi]
  exact ⟨0,fun _ => rfl⟩

theorem stopped_estimates {W : ℝ → partialCurves β γ d r K}
    (hβ₀ : 0 ≤ β) (hE : 0 ≤ E) (hS : 0 ≤ S) (hB : S ≤ B)
    (hW : OnArc (F.truncatedLaw hβ hd K) β (unitPhase β γ d r K) W (Icc 0 S))
    (he : energy (F.truncatedLaw hβ hd K) β 0 (W 0) ≤ E)
    (h₀ : ∀ i : K, ∃ z : Pair, ∀ q, W 0 i q = z) (i : ι) :
    let Λ := ‖parameter β γ d i‖ + 2
    let a := coefficientBound β E
    let P := 1 + 2*E
    LipschitzWith (responseLip Λ a B P)
      (fun p : ↥(Icc 0 B) × Balls β γ d r i => stopped K W hS p.1.val i p.2) ∧
    ∀ t, ∀ q, ‖stopped K W hS t i q‖ ≤ responseRadius Λ a B P := by
  by_cases hi : i ∈ K
  · obtain ⟨z,hz⟩ := h₀ ⟨i,hi⟩
    simp only [stopped, pad_in K _ _ hi]
    exact finite_response hβ₀ hS hB hW (F.dissipative_truncated hβ hd K zero_le_one)
      he ⟨i,hi⟩ hz
  simp only [stopped, pad_out K _ _ hi, zero_apply, norm_zero]
  refine ⟨LipschitzWith.of_dist_le_mul ?_,fun _ _ => ?_⟩
  · intro p q
    rw [dist_self]
    exact mul_nonneg (by positivity) dist_nonneg
  unfold responseRadius
  positivity

theorem extract_stopped [Countable ι] {I : ℕ → Finset ι} {s : ℕ → ℝ}
    {W : ∀ n, ℝ → partialCurves β γ d r (I n)}
    (hβ₀ : 0 ≤ β) (hE : 0 ≤ E) (hs : ∀ n, 0 ≤ s n) (hB : ∀ n, s n ≤ B)
    (hW : ∀ n, OnArc (F.truncatedLaw hβ hd (I n)) β (unitPhase β γ d r (I n))
      (W n) (Icc 0 (s n)))
    (he : ∀ n, energy (F.truncatedLaw hβ hd (I n)) β 0 (W n 0) ≤ E)
    (h₀ : ∀ n, ∀ i : I n, ∃ z : Pair, ∀ q, W n 0 i q = z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → Curves (Balls β γ d r),
      (∀ i, ContinuousOn (fun t => g t i) (Icc 0 B)) ∧
      ∀ i, TendstoUniformlyOn
        (fun n t => stopped (I (φ n)) (W (φ n)) (hs (φ n)) t i)
        (fun t => g t i) atTop (Icc 0 B) := by
  have h (n : ℕ) := F.stopped_estimates hβ hd (I n) hβ₀ hE (hs n) (hB n)
    (hW n) (he n) (h₀ n)
  exact extract_packets (Ω := Balls β γ d r)
    (G := fun n => stopped (I n) (W n) (hs n))
    (K := fun i => responseLip (‖parameter β γ d i‖ + 2) (coefficientBound β E) B (1+2*E))
    (R := fun i => responseRadius (‖parameter β γ d i‖ + 2) (coefficientBound β E) B (1+2*E))
    (fun i n => (h n i).1) (fun i n t _ => (h n i).2 t)

end Damping.Clusters.Narrow
