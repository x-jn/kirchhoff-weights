module

public import Weights.PhasePrepared
public import Weights.PhaseBand

@[expose] public section

/-!
# Half-transfer approximations on a prepared route

The analytic approximation for a hyperbolic half stops before its
outgoing flight. We insert the actual flight, both in the chronological
transfer and in the rank-one factor. On elliptic halves the actual
factor is left unchanged.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.BandLimit Cascade.PassiveRoute Finset

variable {r : HalfStay.Route} {K M a b j : ℕ} {i : Label} {B A ε η : ℝ}
    {S H g : ℕ → ℝ} {e : ℕ → ℕ} {T : Label → ℕ → Op}

def halfEnd (S H : ℕ → ℝ) (e : ℕ → ℕ) (j : ℕ) :=
  if j%2 = 0 then outCut S H e (j/2) else halfCut S H e (j+1)

def afterReturns (S H : ℕ → ℝ) (e : ℕ → ℕ) (U : ℕ → Op) (j : ℕ) : Op :=
  if j%2 = 0 then U (outCut S H e (j/2)) else 1

def imageAt (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ) (T : Label → ℕ → Op)
    (i : Label) (j : ℕ) :=
  afterReturns S H e (T i) j (returnVector (r.data i j))

open scoped Classical in
def comparison (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ) (T : Label → ℕ → Op)
    (i : Label) (j : ℕ) :=
  if r.H i (halfMark j) then rank (imageAt r S H e T i j) (r.model.w i j)
  else travel (T i) (halfCut S H e j) (halfCut S H e (j+1))

theorem image_even (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ) (T : Label → ℕ → Op)
    (i : Label) (m : ℕ) :
    imageAt r S H e T i (2*m) = T i (outCut S H e m) (beforeFlight r i m) := by
  rw [imageAt,afterReturns,ite_eq_left (show 2*m%2 = 0 by omega),
    show 2*m/2 = m by omega]
  rfl

theorem image_odd (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ) (T : Label → ℕ → Op)
    (i : Label) (hj : j%2 ≠ 0) :
    imageAt r S H e T i j = r.model.v i j := by
  rw [imageAt,afterReturns,ite_eq_right hj,return_odd _ _ hj]
  rfl

/-- The input consists entirely of estimates before any gluing.
The signed multipliers are one on flights and elliptic returns. -/
def HalfEstimates (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ) (T : Label → ℕ → Op)
    (K M : ℕ) (i : Label) (g : ℕ → ℝ) (A ε : ℝ) : Prop :=
  (∀ m, m ∈ retained K M i → g (outCut S H e m) = 1) ∧
  ∀ j, j/2 ∈ retained K M i →
    ProductBound (scaled (T i) g) (halfCut S H e j) (halfEnd S H e j) A ∧
    (¬r.H i (halfMark j) → ∀ s, halfCut S H e j ≤ s → s < halfCut S H e (j+1) → g s = 1) ∧
    (r.H i (halfMark j) →
      ‖travel (scaled (T i) g) (halfCut S H e j) (halfEnd S H e j) -
        rank (returnVector (r.data i j)) (r.model.w i j)‖ ≤ ε)

theorem LocalBounds.after (h : LocalBounds r S H e K M T A)
    (hA : 1 ≤ A) (hj : j/2 ∈ retained K M i) :
    (afterReturns S H e (T i) j).det = 1 ∧ ‖afterReturns S H e (T i) j‖ ≤ A := by
  unfold afterReturns
  split
  · exact ⟨h.1 _ _,h.2.1 _ _ hj⟩
  · exact ⟨segment_det_one (h.1 i) 0 0,by rw [norm_one]; exact hA⟩

theorem LocalBounds.comparison_elliptic (h : LocalBounds r S H e K M T A)
    (hA : 1 ≤ A) (hj : j/2 ∈ retained K M i) (hell : ¬ r.H i (halfMark j)) :
    Lower A⁻¹ (comparison r S H e T i j) ∧ comparison r S H e T i j =
      travel (T i) (halfCut S H e j) (halfCut S H e (j+1)) := by
  rw [comparison,ite_eq_right hell]
  refine ⟨lower_of_det (zero_lt_one.trans_le hA) (segment_det_one (h.1 i) _ _) ?_,rfl⟩
  exact (h.2.2 _ _ hj hell).travel_le (halfCut_mono _ _ _ (Nat.le_succ j))

theorem LocalBounds.comparison_hyperbolic (h : LocalBounds r S H e K M T A)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hend : EndpointBounds r K B)
    (hj : j/2 ∈ retained K M i) (hh : r.H i (halfMark j)) :
    ((A*B)⁻¹)^2 ≤ ‖rank (imageAt r S H e T i j) (r.model.w i j)‖ ∧
    ‖imageAt r S H e T i j‖ ≤ A*B ∧ ‖r.model.w i j‖ ≤ A*B := by
  obtain ⟨hd,hn⟩ := h.after hA hj
  obtain ⟨hv,hv',hw,hw'⟩ := hend i j (mem_retained.mp hj).1 hh
  have ha := zero_lt_one.trans_le hA
  have hb := zero_lt_one.trans_le hB
  have hBA := le_mul_of_one_le_left hb.le hA
  have hl : (A*B)⁻¹ ≤ ‖imageAt r S H e T i j‖ := by
    rw [mul_inv_rev,mul_comm]
    exact (mul_le_mul_of_nonneg_left hv (inv_pos.mpr ha).le).trans
      ((lower_of_det ha hd hn).apply (inv_pos.mpr ha).le _)
  rw [norm_rank,pow_two]
  exact ⟨mul_le_mul ((inv_anti₀ hb hBA).trans hw) hl (by positivity) (norm_nonneg _),
    ((afterReturns S H e (T i) j).le_opNorm _).trans
      (mul_le_mul hn hv' (norm_nonneg _) ha.le),hw'.trans hBA⟩

/-- Inserting a flight at the outer cut preserves the approximation
with a single loss A, and the subproduct bound with cost A². -/
theorem HalfEstimates.glue (h : HalfEstimates r S H e T K M i g A ε)
    (hu : LocalBounds r S H e K M T A) (hA : 1 ≤ A) (hε : 0 ≤ ε)
    (hj : j/2 ∈ retained K M i) :
    ProductBound (scaled (T i) g) (halfCut S H e j) (halfCut S H e (j+1)) (A^2) ∧
    ‖travel (scaled (T i) g) (halfCut S H e j) (halfCut S H e (j+1)) -
      comparison r S H e T i j‖ ≤ A*ε := by
  have ha := zero_le_one.trans hA
  obtain ⟨hb,hell,hyp⟩ := h.2 _ hj
  have he : ProductBound (scaled (T i) g) (halfCut S H e j) (halfCut S H e (j+1)) (A^2) ∧
      travel (scaled (T i) g) (halfCut S H e j) (halfCut S H e (j+1)) =
        afterReturns S H e (T i) j * travel (scaled (T i) g) (halfCut S H e j)
          (halfEnd S H e j) := by
    by_cases hj' : j%2 = 0
    · have hs : halfCut S H e j ≤ outCut S H e (j/2) := by
        rw [halfCut,ite_eq_left hj']
        exact middle_le_out ..
      have hf : scaled (T i) g (outCut S H e (j/2)) = T i (outCut S H e (j/2)) := by
        rw [scaled,h.1 _ hj,inv_one,one_smul]
      have hn : halfCut S H e (j+1) = outCut S H e (j/2)+1 := by
        rw [show j+1 = 2*(j/2)+1 by omega,halfCut_odd,inCut_next]
      rw [halfEnd,ite_eq_left hj'] at hb
      rw [hn,halfEnd,ite_eq_left hj',afterReturns,ite_eq_left hj',pow_two]
      refine ⟨ProductBound.join hA hA hb (ProductBound.one hA (by rw [hf]; exact hu.2.1 _ _ hj)),?_⟩
      rw [travel_split _ hs (Nat.le_succ _),travel_one,hf]
    · rw [halfEnd,ite_eq_right hj'] at hb
      rw [halfEnd,ite_eq_right hj',afterReturns,ite_eq_right hj',one_mul,pow_two]
      exact ⟨hb.mono (le_mul_of_one_le_right ha hA),rfl⟩
  refine ⟨he.1,?_⟩
  by_cases hh : r.H i (halfMark j)
  · rw [comparison,ite_eq_left hh,he.2,imageAt]
    exact (rank_after_flight ..).trans
      (mul_le_mul (hu.after hA hj).2 (hyp hh) (norm_nonneg _) ha)
  · rw [comparison,ite_eq_right hh,travel_congr (U := scaled (T i) g) (V := T i)
      (fun k hk hk' => by rw [scaled,hell hh k hk hk',inv_one,one_smul]),sub_self,norm_zero]
    exact mul_nonneg ha hε

theorem shared_pair
    (hadj : ∀ i j, Gap (bands K) r.H i j (j+1) →
      4*η ≤ |r.model.w i (j+1) (r.model.v i j)|)
    (hη : 0 < η) (S H : ℕ → ℝ) (e : ℕ → ℕ) (T : Label → ℕ → Op)
    (ha : 0 < a) (ha' : a-1 ∈ retained K M i) (hb : a ∈ retained K M i) (hh : r.H i a) :
    η ≤ |r.model.w i (2*a) (imageAt r S H e T i (2*a-1))| := by
  have hg : Gap (bands K) r.H i (2*a-1) (2*a-1+1) := by
    refine ⟨by omega,?_,?_,?_,fun _ _ _ => by omega⟩
    · intro k hk hl
      rcases (show k/2 = a-1 ∨ k/2 = a by omega) with h|h
      · rw [h]
        exact (mem_retained.mp ha').1
      · rw [h]
        exact (mem_retained.mp hb).1
    · rwa [show halfMark (2*a-1) = a by unfold halfMark; omega]
    · rwa [show halfMark (2*a-1+1) = a by unfold halfMark; omega]
  have hv := hadj i _ hg
  rw [show 2*a-1+1 = 2*a by omega] at hv
  rw [image_odd _ _ _ _ _ _ (by omega)]
  exact (show η ≤ 4*η by linarith).trans hv

end Kirchhoff.Weights.Phase
