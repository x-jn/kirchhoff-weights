module

public import Weights.ClusterSignal
public import Damping.ArcsLoss

@[expose] public section

/-!
# Coefficient and loss comparisons for spectral packets

The stiffness estimate uses the first frequency moment of the squared
phase amplitudes. For the loss a second weight measures the damping.
The two stopping times may differ.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset Damping.Arcs

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T t s A M : ℝ} {p : Curves Ω} {Z Y : ℝ → Curves Ω}
  {G : ℝ → ℝ} {R P U L : ι → ℝ}

def integratedBound (H T A M : ℝ) :=
  Real.exp ((factor H T ^ 3 * M + 1) * T) * (factor H T ^ 2 * A)

theorem OnArc.primitive (h : OnArc ν β p Z (Icc 0 T)) (g : OnArc ν β p Y (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : Control H T (rigidity ν β Y))
    (h0 : Envelopes ν p (Z 0) (Y 0) R P U)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (ha : (∑ j, P j * U j) ≤ A) (hm : (∑ j, R j * P j ^ 2) ≤ M) :
    ∃ G : ℝ → ℝ, G 0 = 0 ∧ MonotoneOn G (Icc 0 T) ∧
      (∀ u ∈ Icc 0 T,
        HasDerivWithinAt G |rigidity ν β Z u - rigidity ν β Y u| (Icc 0 T) u) ∧
      (∀ u ∈ Icc 0 T, G u ≤ integratedBound H T A M) ∧
      ∀ u ∈ Icc 0 T, |rigidity ν β Z u - rigidity ν β Y u| ≤
        feedback H T M * (factor H T ^ 2 * A) := by
  have hf := factor_nonneg hc.pos.le T
  have hcont := (hc.continuousOn.sub hd.continuousOn).abs
  obtain ⟨G,hG₀,hG,hr⟩ := exists_monotone_primitive hc.time hcont (fun _ _ => abs_nonneg _)
  have hg (u) (hu : u ∈ Icc 0 T) : 0 ≤ G u :=
    hG₀.symm.trans_le (hG (left_mem_Icc.mpr hc.time) hu hu.1)
  have hQ (u) (hu : u ∈ Icc 0 T) :
      |rigidity ν β Z u - rigidity ν β Y u| ≤
      factor H T ^ 3 * M * G u + factor H T ^ 2 * A := by
    refine (h.rigidity_integrated g hc hd h0 hG₀ hG hr hu).trans ?_
    rw [add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by positivity)) (hg u hu))
      (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  have hC : 0 ≤ factor H T ^ 3 * M := by positivity
  have hgr (u) (hu : u ∈ Icc 0 T) : G u ≤ integratedBound H T A M :=
    affine_growth_bound hr hG₀ hg hC (by positivity) hQ hu
  refine ⟨G,hG₀,hG,hr,hgr,?_⟩
  intro u hu
  exact (hQ u hu).trans ((add_le_add (mul_le_mul_of_nonneg_left (hgr u hu) hC)
    le_rfl).trans_eq (by unfold feedback integratedBound; ring))

theorem OnArc.stable (h : OnArc ν β p Z (Icc 0 T)) (g : OnArc ν β p Y (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : Control H T (rigidity ν β Y))
    (h0 : Envelopes ν p (Z 0) (Y 0) R P U)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (ha : (∑ j, P j * U j) ≤ A) (hm : (∑ j, R j * P j ^ 2) ≤ M)
    (ht : t ∈ Icc 0 T) :
    |rigidity ν β Z t - rigidity ν β Y t| ≤ feedback H T M * (factor H T ^ 2 * A) := by
  obtain ⟨_,_,_,_,_,hf⟩ := h.primitive g hc hd h0 hA hM ha hm
  exact hf _ ht

theorem OnArc.rate_bound (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z))
    (hL : ∀ j, ∀ᵐ q ∂ν j, 0 ≤ (p j q).2 ∧ (p j q).2 ≤ L j)
    (hP : ∀ j, ∀ᵐ q ∂ν j, ‖Z 0 j q‖ ≤ P j) (ht : t ∈ Icc 0 T) :
    |dissipation ν p (Z t)| ≤ 2 * factor H T ^ 2 * ∑ j, L j * P j ^ 2 := by
  unfold dissipation
  rw [abs_mul,abs_of_pos zero_lt_two,mul_assoc,Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)) zero_le_two
  intro j _
  apply average_ae_bound
  filter_upwards [hL j,hP j] with q hd hp
  have hv : |(Z t j q).2| ≤ factor H T * P j :=
    (le_amp_snd _ _).trans ((h.amplitude hc hd.1 ht).trans
      (mul_le_mul_of_nonneg_left hp (factor_nonneg hc.pos.le T)))
  change |(p j q).2 * ((Z t j q).2 * (Z t j q).2)| ≤ _
  rw [← sq, abs_mul, abs_of_nonneg hd.1, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact (mul_le_mul hd.2 (pow_le_pow_left₀ (abs_nonneg _) hv 2) (sq_nonneg _)
    (hd.1.trans hd.2)).trans_eq (by ring)

theorem OnArc.rate_integrated (h : OnArc ν β p Z (Icc 0 T)) (g : OnArc ν β p Y (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : Control H T (rigidity ν β Y))
    (h0 : Envelopes ν p (Z 0) (Y 0) R P U)
    (hL : ∀ j, ∀ᵐ q ∂ν j, |(p j q).2| ≤ L j)
    (hG₀ : G 0 = 0) (hG : MonotoneOn G (Icc 0 T))
    (hr : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt G |rigidity ν β Z u - rigidity ν β Y u| (Icc 0 T) u)
    (ht : t ∈ Icc 0 T) :
    |dissipation ν p (Z t) - dissipation ν p (Y t)| ≤
      2 * (factor H T ^ 2 * (∑ j, L j * P j * U j) +
      factor H T ^ 3 * (∑ j, L j * R j * P j ^ 2) * G t) := by
  unfold dissipation
  rw [← mul_sub,abs_mul,abs_of_pos zero_lt_two,← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ?_) zero_le_two
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← map_sub]
  apply average_ae_bound
  filter_upwards [hL j, h.squares g hc hd h0 hG₀ hG hr ht j] with q hq hs
  change |(p j q).2 * ((Z t j q).2 * (Z t j q).2) -
    (p j q).2 * ((Y t j q).2 * (Y t j q).2)| ≤ _
  rw [← mul_sub, abs_mul, ← sq, ← sq]
  exact (mul_le_mul hq hs.2 (abs_nonneg _) ((abs_nonneg _).trans hq)).trans_eq (by ring)

theorem OnArc.loss_comparison (h : OnArc ν β p Z (Icc 0 T)) (g : OnArc ν β p Y (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : Control H T (rigidity ν β Y))
    (h0 : Envelopes ν p (Z 0) (Y 0) R P U)
    (hL : ∀ j, ∀ᵐ q ∂ν j, 0 ≤ (p j q).2 ∧ (p j q).2 ≤ L j)
    (hLR : 0 ≤ ∑ j, L j * R j * P j ^ 2)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (ha : (∑ j, P j * U j) ≤ A) (hm : (∑ j, R j * P j ^ 2) ≤ M)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    |loss ν p Z 0 t - loss ν p Y 0 s| ≤
      2 * (factor H T ^ 2 * (∑ j, L j * P j * U j) +
        factor H T ^ 3 * (∑ j, L j * R j * P j ^ 2) * integratedBound H T A M) * t +
      2 * factor H T ^ 2 * (∑ j, L j * P j ^ 2) * |t-s| := by
  obtain ⟨G,hG₀,hG,hr,hgr,_⟩ := h.primitive g hc hd h0 hA hM ha hm
  have hf := factor_nonneg hc.pos.le T
  refine integral_sub_le_moving ht hs h.continuous_dissipation g.continuous_dissipation ?_ ?_
  · intro u hu
    have hl (j) : ∀ᵐ q ∂ν j, |(p j q).2| ≤ L j :=
      (hL j).mono fun _ hh => (abs_of_nonneg hh.1).trans_le hh.2
    exact (h.rate_integrated g hc hd h0 hl hG₀ hG hr hu).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hgr u hu) (by positivity))) zero_le_two)
  intro u hu
  exact g.rate_bound hd hL (fun j => (h0 j).mono fun _ hh =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans hh.2.2.1) hu

end Kirchhoff.Weights.Cluster
