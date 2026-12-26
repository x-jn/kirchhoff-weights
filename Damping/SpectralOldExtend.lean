module

public import Damping.SpectralOldSupport
public import Damping.SpectralOldClock

@[expose] public section

/-!
# Comparing arcs with different finite supports

The retained arc has its original probability laws, old low label,
and old endpoint. Only its coordinates in the distance function
are extended by zero. All three errors share the same distance.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster.Extension
open Set MeasureTheory
open Damping.Arcs (Hit boost)

variable {ι : Type*} {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
  {I J : Finset ι}
  {β H T d θ δ η m σ t s r : ℝ} (p : Curves Ω) {Z : ℝ → Family Ω I} {Y : ℝ → Family Ω J}
  {A : Finset J} {L κ : J → ℝ} {z : I → Pair} {y : J → Pair}
  {f : Family Ω I} {g : Family Ω J} {low j : J}

def gap (I J : Finset ι) (A : Finset J) (L κ : J → ℝ) (β d : ℝ)
    (z : I → Pair) (y : J → Pair) (f : Family Ω I) (g : Family Ω J) :=
  |energy (law ν I) β z f - energy (law ν J) β y g| + d +
    passiveGap A L κ (base I J z) y (lift I J f) g

theorem lift_output (hIJ : I ⊆ J)
    (h : OnArc (law ν I) β (fun i => p i.val) Z (Icc 0 T))
    (k : OnArc (law ν J) β (fun i => p i.val) Y (Icc 0 T))
    (b : Profile (law ν J) β H T (excess L) (fun i => p i.val))
    (a : ParameterScale (law ν J) H r (fun i => p i.val) L)
    (hz : Z 0 = assemble z f) (hy : Y 0 = assemble y g)
    (he : energy (law ν I) β z f ≤ H) (hu : energy (law ν J) β y g ≤ H)
    (hf : ∀ i : J, ∀ hi : i.val ∈ I, ‖f ⟨_,hi⟩‖ ≤ κ i)
    (hg : ∀ i, ‖g i‖ ≤ κ i)
    (hf' : boost H T * (Damping.Arcs.ceiling H * (4 * initialBudget L κ (base I J z))) ≤ 1)
    (hg' : boost H T * (Damping.Arcs.ceiling H * (4 * initialBudget L κ y)) ≤ 1)
    (hl : low ∈ A) (hj : j ∈ A) (hl₀ : low.val ∈ I) (hj₀ : j.val ∈ I)
    (ha : ∀ i ∈ A, ‖replaceV low (base I J z) 0 i - replaceV low y 0 i‖ ≤ d)
    (hθ : θ^2 = 1) (hδ : 0 < δ)
    (hz' : δ ≤ θ * ((z ⟨_,hl₀⟩).2 + meanV (law ν I) ⟨_,hl₀⟩ f))
    (hy' : 0 ≤ θ * ((y low).2 + meanV (law ν J) low g))
    {q : Ω j.val} (hp : 0 ≤ (p j.val q).2) (hρ : |(p j.val q).1| ≤ η) {τ w : ℝ}
    (ht : Hit T τ w σ m (p j.val q).1
      (fun t => (Z t ⟨_,hj₀⟩ q).1) (fun t => (Z t ⟨_,hj₀⟩ q).2) t)
    (hs : Hit T τ w σ m (p j.val q).1
      (fun t => (Y t j q).1) (fun t => (Y t j q).2) s) :
    let K := Damping.Arcs.ceiling H
    let M := chartMoment H
    let D := gap ν I J A L κ β d z y f g
    (∀ u ∈ Icc 0 T,
      |rigidity (law ν I) β Z u - rigidity (law ν J) β Y u| ≤ oldStiffness A β H T δ * D) ∧
      |t-s| ≤ oldTiming A β H T δ η m * D ∧
      |loss (law ν I) (fun i => p i.val) Z 0 t - loss (law ν J) (fun i => p i.val) Y 0 s| ≤
        r * (lossConstant K T M * (chartFactor A β M δ * D) * t +
          durationConstant K T M * |t-s|) := by
  have hh := lift_motion ν hIJ p h
  have h0 : lift I J (Z 0) = assemble (base I J z) (lift I J f) := by
    rw [hz,lift_assemble]
  have he₀ := (lift_energy (β := β) ν hIJ z f).trans_le he
  have hf₀ (i : J) : ‖lift I J f i‖ ≤ κ i := by
    by_cases hi : i.val ∈ I
    · rw [lift_in _ _ hi]
      exact hf i hi
    rw [lift_out _ _ hi,norm_zero]
    exact (norm_nonneg _).trans (hg i)
  have hz₀ : δ ≤ θ * ((base I J z low).2 + meanV (law ν J) low (lift I J f)) := by
    rw [base_in _ _ hl₀,meanV,lift_in _ _ hl₀]
    exact hz'
  have ht₀ : Hit T τ w σ m (p j.val q).1
      (fun t => (lift I J (Z t) j q).1) (fun t => (lift I J (Z t) j q).2) t := by
    simp only [lift_in _ _ hj₀]
    exact ht
  have hv := hh.chart_output k b a h0 hy he₀ hu hf₀ hg hf' hg' hl hj ha hθ hδ hz₀ hy'
    (q := q) hp hρ ht₀ hs
  simpa only [rigidity,lift_coefficient ν hIJ,lift_loss ν hIJ,chartGap,
    lift_energy ν hIJ,gap] using hv

end Kirchhoff.Weights.Cluster.Extension

