module

public import Damping.SpectralOldMarked

@[expose] public section

/-!
# A common estimate for the old coefficient, flight time and loss

The endpoint bound uses the marked oscillator, whose parameter is
unaffected by enlargement of the finite support. The bound for the
loss retains the small damping scale.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster
open Set MeasureTheory
open Damping.Arcs (Hit factor boost)

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T d θ δ η m σ t s r : ℝ} {p : Curves Ω} {Z Y : ℝ → Curves Ω}
  {A : Finset ι} {L κ : ι → ℝ} {z y : ι → Pair} {f g : Curves Ω} {low j : ι}

def oldStiffness (A : Finset ι) (β H T δ : ℝ) :=
  stiffnessConstant (Damping.Arcs.ceiling H) T (chartMoment H) * chartFactor A β (chartMoment H) δ

def oldTiming (A : Finset ι) (β H T δ η m : ℝ) :=
  markedCost (Damping.Arcs.ceiling H) T (chartMoment H + 1)
    (markedFactor A β (chartMoment H) δ) (oldStiffness A β H T δ) η / m

theorem OnArc.chart_output (h : OnArc ν β p Z (Icc 0 T)) (k : OnArc ν β p Y (Icc 0 T))
    (b : Profile ν β H T (excess L) p) (a : ParameterScale ν H r p L)
    (hz : Z 0 = assemble z f) (hy : Y 0 = assemble y g)
    (he : energy ν β z f ≤ H) (hu : energy ν β y g ≤ H)
    (hf : ∀ i, ‖f i‖ ≤ κ i) (hg : ∀ i, ‖g i‖ ≤ κ i)
    (hf' : boost H T * (Damping.Arcs.ceiling H * (4 * initialBudget L κ z)) ≤ 1)
    (hg' : boost H T * (Damping.Arcs.ceiling H * (4 * initialBudget L κ y)) ≤ 1)
    (hl : low ∈ A) (hj : j ∈ A)
    (ha : ∀ i ∈ A, ‖replaceV low z 0 i - replaceV low y 0 i‖ ≤ d)
    (hθ : θ^2 = 1) (hδ : 0 < δ)
    (hz' : δ ≤ θ * ((z low).2 + meanV ν low f))
    (hy' : 0 ≤ θ * ((y low).2 + meanV ν low g))
    {q : Ω j} (hp : 0 ≤ (p j q).2) (hρ : |(p j q).1| ≤ η) {τ w : ℝ}
    (ht : Hit T τ w σ m (p j q).1 (fun t => (Z t j q).1) (fun t => (Z t j q).2) t)
    (hs : Hit T τ w σ m (p j q).1 (fun t => (Y t j q).1) (fun t => (Y t j q).2) s) :
    let K := Damping.Arcs.ceiling H
    let M := chartMoment H
    let D := chartGap ν A L κ β d z y f g
    (∀ u ∈ Icc 0 T, |rigidity ν β Z u - rigidity ν β Y u| ≤ oldStiffness A β H T δ * D) ∧
      |t-s| ≤ oldTiming A β H T δ η m * D ∧
      |loss ν p Z 0 t - loss ν p Y 0 s| ≤
        r * (lossConstant K T M * (chartFactor A β M δ * D) * t +
          durationConstant K T M * |t-s|) := by
  let M := chartMoment H
  let D := chartGap ν A L κ β d z y f g
  have hM : 0 ≤ M := by unfold M chartMoment; positivity
  have hm := b.initial_pair he hu hf hg a.one
    (initialBudget_le_one b.one b.time a.one hf') (initialBudget_le_one b.one b.time a.one hg')
  have hc := b.control h (by rwa [hz,energy_assemble])
    (by rw [hz]; exact b.initial_load he hf a.one hf')
  have hd := b.control k (by rwa [hy,energy_assemble])
    (by rw [hy]; exact b.initial_load hu hg a.one hg')
  have hbase {u : ℝ} (ht₀ : u ∈ Icc 0 T) := h.chart_compare k b a hz hy he hu hf hg hf' hg' hl ha hθ hδ hz' hy'
    ht₀ hs.mem
  have hb (u : ℝ) (hu : u ∈ Icc 0 T) :
      |rigidity ν β Z u - rigidity ν β Y u| ≤ oldStiffness A β H T δ * D := by
    rw [oldStiffness,mul_assoc]
    exact (hbase hu).1
  refine ⟨hb,?_,(hbase ht.mem).2⟩
  have hκ := fun i => (norm_nonneg _).trans (hf i)
  have hsize : ‖Y 0 j q‖ ≤ M+1 := by
    rw [hy]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((initialSize_bound (hf j) (hg j) q).trans
        ((le_mul_of_one_le_left (size_nonneg z y hκ j) (a.one j)).trans (single_moment hm j)))
  have h0 : ‖Z 0 j q - Y 0 j q‖ ≤ markedFactor A β M δ * D := by
    rw [hz,hy]
    exact (initialGap_bound z y f g j q).trans
      (initialGap_chart hl hj ha hθ hδ hz' hy' hf hg a.one hM hm β)
  refine (h.marked_time k hc hd hp hρ hsize h0 hb ht hs).trans_eq ?_
  dsimp only [oldTiming,markedCost,D,M]
  ring

end Kirchhoff.Weights.Cluster

