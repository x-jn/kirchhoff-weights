module

public import Weights.PhaseRoute

@[expose] public section

/-!
# Uniform selection for a prepared physical route

All finite lists, the separation, the phase margin and the required
accuracy are chosen before the stage and the waiting schedule. The
analytic input is a local transfer bound on the old path and a uniform
outgoing half approximation on the finite family of proposals.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.BandLimit Cascade.PassiveRoute Finset

variable {r : HalfStay.Route} {K M a b : ℕ} {i : Label} {B A η : ℝ}
    {S H : ℕ → ℝ} {e : ℕ → ℕ}
    {U V : Label → ℕ → Op} {T : ℕ → Label → ℕ → Op}

def testCost (K : ℕ) (A : ℝ) := A^(2*(4*K+3)+1)

theorem testCost_one (K : ℕ) (hA : 1 ≤ A) : 1 ≤ testCost K A := one_le_pow₀ hA

/-- Local estimates involve one flight or one elliptic half at a time. -/
def LocalBounds (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ)
    (U : Label → ℕ → Op) (A : ℝ) : Prop :=
  (∀ i j, (U i j).det = 1) ∧
  (∀ i a, a ∈ retained K M i → ‖U i (outCut S H e a)‖ ≤ A) ∧
  ∀ i j, j/2 ∈ retained K M i → ¬r.H i (halfMark j) →
    ProductBound (U i) (halfCut S H e j) (halfCut S H e (j+1)) A

theorem LocalBounds.test (h : LocalBounds r S H e K M U A) (hA : 1 ≤ A)
    (t : MarkTest K r.H i a b) (hb : b ≤ M) :
    ProductBound (U i) (outCut S H e a) (inCut S H e b) (testCost K A) := by
  have hl := t.lt
  rw [← halfCut_in]
  refine t.through hA (by omega) le_rfl (h.2.1 i a (mem_retained.mpr
    ⟨t.edges _ le_rfl hl,hl.trans_le hb⟩)) ?_
  intro j hj hh _ hk
  exact h.2.2 _ _ (mem_retained.mpr ⟨hj,by omega⟩) hh

theorem LocalBounds.toMiddle (h : LocalBounds r S H e K M U A) (hA : 1 ≤ A)
    (t : MarkTest K r.H i a (M+1)) (ha : a < M) :
    let P := travel (U i) (outCut S H e a) (middle S H e M)
    ‖P‖ ≤ testCost K A ∧ Lower (testCost K A)⁻¹ P := by
  have hb : ProductBound (U i) (outCut S H e a) (middle S H e M) (testCost K A) := by
    rw [← halfCut_even]
    refine t.through hA (by omega) (by omega) (h.2.1 i a (mem_retained.mpr
      ⟨t.edges _ le_rfl t.lt,ha⟩)) ?_
    intro j hj hh _ hk
    exact h.2.2 _ _ (mem_retained.mpr ⟨hj,by omega⟩) hh
  have hn := hb.travel_le (out_lt_middle S H e ha).le
  exact ⟨hn,lower_of_det (zero_lt_one.trans_le (testCost_one K hA))
    (segment_det_one (h.1 i) _ _) hn⟩

/-- Estimates on the proposed outgoing family. The same sequence θ
works for every outgoing count for a fixed label. Only the final W
increments of this sequence must be close to the nominal angle. -/
def OutgoingEstimates (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (K M : ℕ) (T : ℕ → Label → ℕ → Op) (ε τ : ℝ) : Prop :=
  (∀ i, M ∈ bands K i → r.H i M → r.H i (M+1) →
    ∀ n ∈ window S H K M, ‖r.flight i M - T n i (middle S H e M+n)‖ ≤ ε) ∧
  ∀ i, M ∈ bands K i → ¬r.H i M → r.H i (M+1) →
    ∃ θ : ℕ → ℝ, (∀ j, minimum S H M ≤ j → j < minimum S H M + width K →
      |θ j - Elliptic.angle (r.U i M)| ≤ τ) ∧
    ∀ n ∈ window S H K M,
      ‖r.model.D i (2*M) * Elliptic.turn (Elliptic.J (r.U i M)) (accumulated θ n) -
        segment (T n i) (middle S H e M) (n+1)‖ ≤ ε

theorem accuracy {x : Plane} {y : Row} {P : Op}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hη : 0 < η) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hp : ‖P‖ ≤ A) : ‖y‖ * (η/(A*B^2) * ‖P x‖) ≤ η := by
  have hA' := zero_lt_one.trans_le hA
  have hB' := zero_lt_one.trans_le hB
  have h := (P.le_opNorm _).trans (mul_le_mul hp hx (norm_nonneg _) hA'.le)
  refine (mul_le_mul hy (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity) hB'.le).trans_eq ?_
  field_simp

/-- The number of previous tests does not enter the error bound. -/
theorem prepared_close {C : ℝ} {w : ℕ → ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hB : EndpointBounds r K B)
    (hU : LocalBounds r S H e K M U A) (hV : LocalBounds r S H e K M V A)
    (hw : ∀ s < middle S H e M, 0 ≤ w s)
    (step : ∀ i a b, MarkTest K r.H i a b → b ≤ M →
      ∀ s, outCut S H e a ≤ s → s < inCut S H e b → ‖U i s - V i s‖ ≤ C * w s) :
    Close K r.H M (pathScore S H e (beforeFlight r) (incoming r) U)
      (pathScore S H e (beforeFlight r) (incoming r) V)
      ((max B (testCost K A))^4 * C * ∑ s ∈ range (middle S H e M), w s) := by
  refine pathScore_close (le_max_of_le_right (zero_le_one.trans (testCost_one K hA)))
    hC hw ?_ step
  intro i a b t hb
  obtain ⟨_,hx,_,hy⟩ := hB.atTest t
  exact ⟨le_max_of_le_left hx,le_max_of_le_left hy,
    (hU.test hA t hb).mono (le_max_right ..),(hV.test hA t hb).mono (le_max_right ..)⟩

/-- The same η, matrix accuracy ε and angular increment accuracy τ work
at every edge, for any pair of short and long waiting schedules. -/
theorem prepared_selection (hr : Prepared r K) (hA : 1 ≤ A) :
    ∃ η ε τ : ℝ, 0 < η ∧ η < 1 ∧ 0 < ε ∧ 0 < τ ∧
      (∀ i j, Gap (bands K) r.H i j (j+1) → 4*η ≤ |r.model.w i (j+1) (r.model.v i j)|) ∧
      ∀ (S H : ℕ → ℝ) (e : ℕ → ℕ) (M : ℕ) (U : Label → ℕ → Op)
        (T : ℕ → Label → ℕ → Op) (level : ℝ),
      (∀ j, e j ≤ width K) → level ≤ 3*η →
      Pass K r.H M (pathScore S H e (beforeFlight r) (incoming r) U) level →
      LocalBounds r S H e K M U A →
      (∀ n ∈ window S H K M, ∀ i s, s < middle S H e M → T n i s = U i s) →
      OutgoingEstimates r S H e K M T ε τ →
      ∃ n ∈ window S H K M, (∀ j, schedule S H e M n j ≤ width K) ∧
        (∀ j < M, schedule S H e M n j = e j) ∧
        NewPass K r.H M (proposedScore S H e M (beforeFlight r) (incoming r) T n) (3*η) ∧
        Pass K r.H (M+1) (proposedScore S H e M (beforeFlight r) (incoming r) T n) level ∧
        ∀ v loss, Close K r.H (M+1)
          (proposedScore S H e M (beforeFlight r) (incoming r) T n) v loss →
          Pass K r.H (M+1) v (level-loss) ∧ NewPass K r.H M v (3*η-loss) := by
  obtain ⟨B,hB,hend⟩ := endpoint_bounds hr
  obtain ⟨D,hD⟩ := hr.realize.1.bounds
  obtain ⟨mats,scores,hell,hnr,hf,hmat,hsc⟩ := Coupled.phase_lists hr
  let δ := min D (testCost K A)⁻¹
  have hu := testCost_one K hA
  have hu' := zero_lt_one.trans_le hu
  have hB' := zero_lt_one.trans_le hB
  have hδ : 0 < δ := lt_min hD.pos (inv_pos.mpr hu')
  obtain ⟨c,σ,η,hc,hσ,sep,hη,hη',hscore,hamp,ha⟩ :=
    operator_margins K mats scores hell hnr hf (inv_pos.mpr hB') hδ
  let ε := η / (testCost K A * B^2)
  refine ⟨η,ε,tolerance (width K) σ,hη,hη',by unfold ε; positivity,tolerance_pos _ hσ,
    fun i j g => hscore _ (hsc i j g),?_⟩
  intro S H e M U T level he hlevel prior hlocal hpre hest
  refine choose_edge hσ sep hc hamp hscore ha he hlevel prior hpre ?_ ?_
  · intro i hi hl ht
    have t : MarkTest K r.H i M (M+1) := adjacent_iff.mpr ⟨hi,hl,ht⟩
    obtain ⟨_,hx,_,hy⟩ := hend.atTest t
    refine ⟨r.flight i M,ε,?_,?_,hest.1 i hi hl ht⟩
    · rw [flight_score hr hi]
      apply hsc i (2*M)
      rw [show 2*M+1 = 2*(M+1)-1 by omega]
      exact markTest_iff_gap.mp t
    · exact accuracy (P := 1) hu hB hη hx hy (by rw [norm_one]; exact hu)
  · intro i a t hlt
    obtain ⟨hx,hx',hy,hy'⟩ := hend.atTest t
    obtain ⟨hP,hP'⟩ := hlocal.toMiddle hA t hlt
    obtain ⟨θ,hθ,hprod⟩ := hest.2 i t.last_edge (t.last_elliptic hlt) t.right
    have hmem : 2*M/2 ∈ bands K i := by rw [show 2*M/2=M by omega]; exact t.last_edge
    have hmark : halfMark (2*M) = M := by unfold halfMark; omega
    have hnh : ¬r.H i (halfMark (2*M)) := by rw [hmark]; exact t.last_elliptic hlt
    have hU := hmat i (2*M) hmem hnh
    rw [hmark] at hU
    exact ⟨hy,hx,hP'.mono (min_le_right ..),r.U i M,hU,r.model.D i (2*M),θ,ε,
      (hD.fixed i (2*M) hmem hnh).mono (min_le_left ..),
      accuracy hu hB hη hx' hy' hP,hθ,hprod⟩

end Kirchhoff.Weights.Phase
