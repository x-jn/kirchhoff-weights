module

public import Damping.ArcsStability
public import Weights.ClusterBalance

@[expose] public section

/-!
# Spectral versions of the common-coefficient estimates

The parameter upper bounds are needed only almost everywhere. Each
spectral measure has total mass one. Integration of the scalar
estimates therefore gives the same constants as for finitely many
isolated frequencies.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset Damping.Arcs

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T t : ℝ} {p : Curves Ω} {Z Y : ℝ → Curves Ω}
  {G : ℝ → ℝ} {R P U : ι → ℝ}

def rigidity (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (β : ℝ) (Z : ℝ → Curves Ω) : ℝ → ℝ :=
  fun t => coefficient ν β (Z t)

theorem OnArc.damped (h : OnArc ν β p Z (Icc 0 T)) (j : ι) (q : Ω j) :
    Damped T (p j q).1 ((p j q).2 / 2) (rigidity ν β Z)
      (fun t => (Z t j q).1) (fun t => (Z t j q).2) := by
  intro u hu
  have hd := h.pointwise hu j q
  constructor
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u hd
  rw [show 2 * ((p j q).2 / 2) = (p j q).2 by ring]
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u hd

theorem OnArc.amplitude (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) {j : ι} {q : Ω j} (hp : 0 ≤ (p j q).2)
    (ht : t ∈ Icc 0 T) : ‖Z t j q‖ ≤ factor H T * ‖Z 0 j q‖ :=
  hc.damped (div_nonneg hp zero_le_two) (h.damped j q) ht

theorem OnArc.variation (h : OnArc ν β p Z (Icc 0 T)) (g : OnArc ν β p Y (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : Control H T (rigidity ν β Y))
    {j : ι} {q : Ω j} (hp : 0 ≤ (p j q).2)
    (hG₀ : G 0 = 0) (hG : MonotoneOn G (Icc 0 T))
    (hr : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt G |rigidity ν β Z u - rigidity ν β Y u| (Icc 0 T) u)
    (ht : t ∈ Icc 0 T) :
    ‖Z t j q - Y t j q‖ ≤ factor H T *
      (‖Z 0 j q - Y 0 j q‖ + |(p j q).1| * (factor H T * ‖Y 0 j q‖) * G t) :=
  by
    have hh := hc.variation hd (div_nonneg hp zero_le_two) (h.damped j q)
      (g.damped j q) hG₀ hG hr ht
    exact hh

/-- Bounds on the parameter and the initial states. The frequency and
damping parameters of the two arcs are identical. -/
def Envelopes (ν : ∀ j, Measure (Ω j)) (p z y : Curves Ω) (R P U : ι → ℝ) : Prop :=
  ∀ j, ∀ᵐ q ∂ν j, (0 ≤ (p j q).2) ∧ |(p j q).1| ≤ R j ∧
    ‖z j q‖ + ‖y j q‖ ≤ P j ∧ ‖z j q - y j q‖ ≤ U j

theorem OnArc.squares (h : OnArc ν β p Z (Icc 0 T)) (g : OnArc ν β p Y (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : Control H T (rigidity ν β Y))
    (h0 : Envelopes ν p (Z 0) (Y 0) R P U)
    (hG₀ : G 0 = 0) (hG : MonotoneOn G (Icc 0 T))
    (hr : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt G |rigidity ν β Z u - rigidity ν β Y u| (Icc 0 T) u)
    (ht : t ∈ Icc 0 T) (j : ι) :
    ∀ᵐ q ∂ν j,
      |(Z t j q).1^2 - (Y t j q).1^2| ≤
        factor H T ^ 2 * (P j * U j) + factor H T ^ 3 * (R j * P j ^ 2) * G t ∧
      |(Z t j q).2^2 - (Y t j q).2^2| ≤
        factor H T ^ 2 * (P j * U j) + factor H T ^ 3 * (R j * P j ^ 2) * G t := by
  have hg : 0 ≤ G t := hG₀.symm.trans_le (hG (left_mem_Icc.mpr hc.time) ht ht.1)
  have hF := factor_nonneg hc.pos.le T
  filter_upwards [h0 j] with q hh
  obtain ⟨hp,hR,hP,hU⟩ := hh
  have hB := (le_add_of_nonneg_left (norm_nonneg _)).trans hP
  have h1 : ‖Z t j q‖ + ‖Y t j q‖ ≤ factor H T * P j := by
    refine (add_le_add (h.amplitude hc hp ht) (g.amplitude hd hp ht)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hP hF
  have h2 : ‖Z t j q - Y t j q‖ ≤ factor H T *
      (U j + R j * (factor H T * P j) * G t) := by
    refine (h.variation g hc hd hp hG₀ hG hr ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add hU (mul_le_mul_of_nonneg_right ?_ hg)) hF)
    exact mul_le_mul hR (mul_le_mul_of_nonneg_left hB hF) (by positivity)
      ((abs_nonneg _).trans hR)
  have h3 := phase_sq_sub (X := (Z t j q).1) (V := (Z t j q).2)
    (Y := (Y t j q).1) (W := (Y t j q).2) h1 h2
  exact ⟨h3.1.trans_eq (by ring), h3.2.trans_eq (by ring)⟩

theorem average_ae_bound {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (f : C(S,ℝ)) {B : ℝ} (h : ∀ᵐ q ∂μ, |f q| ≤ B) : |average μ f| ≤ B := by
  rw [← Real.norm_eq_abs, average_apply]
  simp_rw [← Real.norm_eq_abs] at h
  simpa using norm_integral_le_of_norm_le_const (f := f) (μ := μ) h

theorem OnArc.rigidity_integrated (h : OnArc ν β p Z (Icc 0 T)) (g : OnArc ν β p Y (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : Control H T (rigidity ν β Y))
    (h0 : Envelopes ν p (Z 0) (Y 0) R P U)
    (hG₀ : G 0 = 0) (hG : MonotoneOn G (Icc 0 T))
    (hr : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt G |rigidity ν β Z u - rigidity ν β Y u| (Icc 0 T) u)
    (ht : t ∈ Icc 0 T) :
    |rigidity ν β Z t - rigidity ν β Y t| ≤
      factor H T ^ 2 * (∑ j, P j * U j) + factor H T ^ 3 * (∑ j, R j * P j ^ 2) * G t := by
  unfold rigidity coefficient
  rw [add_sub_add_left_eq_sub, strain_zero, strain_zero, ← sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [← map_sub]
  apply average_ae_bound
  filter_upwards [h.squares g hc hd h0 hG₀ hG hr ht j] with q hq
  change |(Z t j q).1*(Z t j q).1 - (Y t j q).1*(Y t j q).1| ≤ _
  rw [← sq, ← sq]
  exact hq.1

end Kirchhoff.Weights.Cluster
