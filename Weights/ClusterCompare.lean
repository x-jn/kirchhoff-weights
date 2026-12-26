module

public import Weights.ClusterChart
public import Weights.ClusterInitial

@[expose] public section

/-!
# Joint estimates in the finite section coordinates

The same distance controls the stiffness and the loss. The loss
estimate keeps the small damping factor even for different terminal
times. The weight L may equal one on the active set and the frequency
scale on its complement.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open Damping.Arcs (boost ceiling_ge factor_nonneg feedback_ge_one)

variable {ι : Type*} [Fintype ι] {A : Finset ι}
  {L κ : ι → ℝ} {z y : ι → Pair} {low : ι} {d H T : ℝ}

theorem initialBudget_nonneg (κ : ι → ℝ) (z : ι → Pair) (hL : ∀ j, 1 ≤ L j) :
    0 ≤ initialBudget L κ z :=
  sum_nonneg fun j _ => add_nonneg
    (mul_nonneg (excess_nonneg hL j) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem initialBudget_le_one (hH : 1 ≤ H) (hT : 0 ≤ T) (hL : ∀ j, 1 ≤ L j)
    (hb : boost H T * (Damping.Arcs.ceiling H * (4 * initialBudget L κ z)) ≤ 1) :
    initialBudget L κ z ≤ 1 := by
  have h0 := zero_le_one.trans hH
  have h1 := hH.trans (ceiling_ge h0)
  have h2 : 1 ≤ boost H T := by
    unfold boost
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.mpr (by positivity))
  have h3 := initialBudget_nonneg κ z hL
  refine le_trans ?_ hb
  refine le_trans (le_mul_of_one_le_left h3 (by norm_num : (1:ℝ) ≤ 4)) ?_
  refine le_trans (le_mul_of_one_le_left (by positivity) h1) ?_
  exact le_mul_of_one_le_left (by positivity) h2

def chartMoment (H : ℝ) := 12 * H ^ 2 + 24 * 1

variable {Ω : ι → Type*} [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ν j)]
  {f g p : Curves Ω} {θ δ β r t s : ℝ} {Z Y : ℝ → Curves Ω}

omit [Fintype ι] [∀ j, CompactSpace (Ω j)]
  [∀ j, OpensMeasurableSpace (Ω j)] [∀ j, IsProbabilityMeasure (ν j)] in
theorem ParameterScale.enlarge (b : ParameterScale ν H r p L) {K : ℝ} (h : H ≤ K) :
    ParameterScale ν K r p L := by
  refine ⟨b.one,b.scale,?_,b.damp⟩
  intro j
  filter_upwards [b.freq j] with q hq
  exact hq.trans (mul_le_mul_of_nonneg_right h (zero_le_one.trans (b.one j)))

theorem OnArc.chart_compare (h : OnArc ν β p Z (Icc 0 T)) (k : OnArc ν β p Y (Icc 0 T))
    (b : Profile ν β H T (excess L) p) (q : ParameterScale ν H r p L)
    (hz : Z 0 = assemble z f) (hy : Y 0 = assemble y g)
    (he : energy ν β z f ≤ H) (hu : energy ν β y g ≤ H)
    (hf : ∀ j, ‖f j‖ ≤ κ j) (hg : ∀ j, ‖g j‖ ≤ κ j)
    (hf' : boost H T * (Damping.Arcs.ceiling H * (4 * initialBudget L κ z)) ≤ 1)
    (hg' : boost H T * (Damping.Arcs.ceiling H * (4 * initialBudget L κ y)) ≤ 1)
    (hl : low ∈ A)
    (ha : ∀ j ∈ A, ‖replaceV low z 0 j - replaceV low y 0 j‖ ≤ d)
    (hθ : θ^2 = 1) (hδ : 0 < δ)
    (hz' : δ ≤ θ * ((z low).2 + meanV ν low f))
    (hy' : 0 ≤ θ * ((y low).2 + meanV ν low g))
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    let K := Damping.Arcs.ceiling H
    let M := chartMoment H
    let D := chartFactor A β M δ * chartGap ν A L κ β d z y f g
    |rigidity ν β Z t - rigidity ν β Y t| ≤ stiffnessConstant K T M * D ∧
    |loss ν p Z 0 t - loss ν p Y 0 s| ≤
      r * (lossConstant K T M * D * t + durationConstant K T M * |t-s|) := by
  have hc := b.control h (by rwa [hz,energy_assemble])
    (by rw [hz]; exact b.initial_load he hf q.one hf')
  have hd := b.control k (by rwa [hy,energy_assemble])
    (by rw [hy]; exact b.initial_load hu hg q.one hg')
  have hM : 0 ≤ chartMoment H := by unfold chartMoment; positivity
  have hm := b.initial_pair he hu hf hg q.one
    (initialBudget_le_one b.one b.time q.one hf') (initialBudget_le_one b.one b.time q.one hg')
  have hD := pathGap_chart ν hl ha hθ hδ hz' hy' hf hg q.one hM hm β
  have b' := q.enlarge (ceiling_ge b.pos.le)
  have hK := hc.pos.le
  have hf₀ := factor_nonneg hK T
  have hx : 0 ≤ stiffnessConstant (Damping.Arcs.ceiling H) T (chartMoment H) := by
    have := feedback_ge_one hK (mul_nonneg hK hM) T
    unfold stiffnessConstant
    positivity
  have hv : 0 ≤ lossConstant (Damping.Arcs.ceiling H) T (chartMoment H) := by
    unfold lossConstant integratedBound
    positivity
  constructor
  · exact (h.stiffness_delta k hc hd b' hz hy hf hg hM hm ht).trans
      (mul_le_mul_of_nonneg_left hD hx)
  exact (h.loss_delta k hc hd b' hz hy hf hg hM hm ht hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hD hv) ht.1) le_rfl) q.scale)

end Kirchhoff.Weights.Cluster
