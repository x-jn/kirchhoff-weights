module

public import Weights.PhasePlacement
public import Weights.PhasePull
public import Weights.PhaseRates

@[expose] public section

/-!
# From raw samples to the analytic inputs of the preparation theorem

The divisor sequence is defined from the orbit. Its trace estimate is
needed only at the three distinguished marks. The error on a flight is
not charged to the approximation of the rank-one return product.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute

variable {r : HalfStay.Route} {K M a b j m : ℕ} {i : Label}
    {S H : ℕ → ℝ} {e : ℕ → ℕ} {T : Label → ℕ → Op} {A B ε η μ : ℝ}

def Observations (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (K M : ℕ) (T : Label → ℕ → Op) (A ε μ : ℝ) : Prop :=
  (∀ i k, (T i k).det = 1) ∧
  ∀ i j, j/2 ∈ retained K M i →
    Raw (r.data i j) (observed r S H e T i j) A ε μ

theorem Observations.flight (h : Observations r S H e K M T A ε μ)
    (hm : m ∈ retained K M i) : ‖T i (outCut S H e m)‖ ≤ A := by
  have he := (h.2 i (2*m) (by rw [show 2*m/2 = m by omega]; exact hm)).1.1
    (show 2*m % 2 = 0 by omega)
  simpa only [observed,sample,block_end,halfEnd_even] using he

theorem Observations.elliptic (h : Observations r S H e K M T A ε μ)
    (hj : j/2 ∈ retained K M i) (he : ¬r.H i (halfMark j)) :
    ∀ k, halfCut S H e j ≤ k → k < halfCut S H e (j+1) →
      divisors r S H e T i k = 1 :=
  fun _ hl hu => place_constant (f := periodFactor r S H e T i)
    ((h.2 i j hj).2.1 he) hl hu

theorem Observations.half (h : Observations r S H e K M T A ε μ)
    (hA : 1 ≤ A) (i : Label) :
    HalfEstimates r S H e T K M i (divisors r S H e T i) (A^2) ε := by
  refine ⟨fun m _ => place_flight ..,?_⟩
  intro j hj
  have hx := h.2 i j hj
  have ha : A ≤ A^2 := by rw [pow_two]; exact le_mul_of_one_le_right (zero_le_one.trans hA) hA
  refine ⟨hx.1.bound.mono ha,h.elliptic hj,?_⟩
  intro hh
  rw [← signed_travel]
  exact hx.2.2.2 hh

theorem Observations.local_bounds (h : Observations r S H e K M T A ε μ)
    (hA : 1 ≤ A) : LocalBounds r S H e K M T (A^2) := by
  rw [pow_two]
  have h₀ := le_mul_of_one_le_right (zero_le_one.trans hA) hA
  refine ⟨h.1,fun _ _ hm => (h.flight hm).trans h₀,?_⟩
  intro i j hj he
  have hu : ProductBound (T i) (halfCut S H e j) (halfEnd S H e j) A := by
    intro u n hs ht
    have hb := (h.2 i j hj).1.bound u n hs ht
    have ht' := ht.trans (block_order S H e j).2
    have heq : segment (scaled (T i) (divisors r S H e T i)) u n = segment (T i) u n := by
      have hx := travel_congr (U := scaled (T i) (divisors r S H e T i)) (V := T i)
        (a := u) (b := u+n) (fun k hl hk => by
          rw [scaled,h.elliptic hj he k (hs.trans hl) (hk.trans_le ht'),inv_one,one_smul])
      simpa only [travel,Nat.add_sub_cancel_left] using hx
    rwa [heq] at hb
  by_cases hev : j%2 = 0
  · rw [halfEnd,ite_eq_left hev] at hu
    have hnext : halfCut S H e (j+1) = outCut S H e (j/2)+1 := by
      rw [show j+1 = 2*(j/2)+1 by omega,halfCut_odd,inCut_next]
    rw [hnext]
    exact ProductBound.join hA hA hu (ProductBound.one hA (h.flight hj))
  · rw [halfEnd,ite_eq_right hev] at hu
    exact hu.mono h₀

theorem Observations.tracks (h : Observations r S H e K M T A ε μ)
    (hr : PreparationRate r μ) (hμ : 0 ≤ μ)
    (cov : ∀ j, 2*a ≤ j → j < 2*b → j/2 ∈ retained K M i) :
    Tracks r i μ S H e (divisors r S H e T i) (middle S H e a) (middle S H e b) := by
  intro k hl hu m hm hk
  rw [← halfCut_even] at hl hu
  obtain ⟨j,hj,rfl⟩ := in_stay_half hk
  have hx := hj.inside hl hu
  have hh : r.H i (halfMark j) := (hr _ _ hm (Elliptic.tr (r.U i (halfMark j))) (by simpa using hμ)).1
  rw [divisors,place_at _ hj]
  exact (h.2 i j (cov j hx.1 hx.2)).2.2.1 hh _

theorem Observations.past (h : Observations r S H e K M T A ε μ)
    (hr : PreparationRate r μ) (hμ : 0 ≤ μ) (hi : introEdge i ≤ M) :
    Tracks r i μ S H e (divisors r S H e T i) (pastStart S H e K i) (pastStop S H e i) :=
  h.tracks hr hμ (past_halves hi K).2

theorem Observations.future (h : Observations r S H e K M T A ε μ)
    (hr : PreparationRate r μ) (hμ : 0 ≤ μ) (i : Label) :
    Tracks r i μ S H e (divisors r S H e T i) (futureStart S H e i) (futureStop S H e K M i) :=
  h.tracks hr hμ (future_halves K M i).2

/-- Only the raw return estimates, not a multiplier sequence or a
pre-existing line, are requested from the observed path. -/
theorem observed_lines (hr : Prepared r K) (hK : 1 ≤ K) (hA : 1 ≤ A)
    (hη : 0 < η) (hadj : Adjacent r K η) :
    ∃ B c : ℝ, 1 ≤ B ∧ 0 < c ∧ ∀ θ : ℝ, 0 < θ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (μ : ℝ) (S H : ℕ → ℝ) (e : ℕ → ℕ) (M : ℕ)
        (T : Label → ℕ → Op),
      Observations r S H e K M T A ε μ → RoutePass r S H e T K M η →
      ∀ i, BothEnds r S H e K M i (T i) (divisors r S H e T i) B c θ := by
  obtain ⟨B,c,hB,hc,hw⟩ := prepared_lines hr hK (one_le_pow₀ hA (n := 2)) hη hadj
  refine ⟨B,c,hB,hc,?_⟩
  intro θ hθ
  obtain ⟨ε,hε,hq⟩ := hw θ hθ
  exact ⟨ε,hε,fun _ _ _ _ _ _ h hp i =>
    hq _ _ _ _ _ i _ (h.local_bounds hA) hp (fun _ => divisors_one ..) (h.half hA i)⟩

end Kirchhoff.Weights.Phase
