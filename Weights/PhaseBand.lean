module

public import Weights.PhaseProducts
public import Weights.PhaseScale

@[expose] public section

/-!
# Prepared lines from retained tests and estimates on one half-stay

The small parameter ε controls a single normalized hyperbolic
half-transfer. All elliptic factors in the comparison chain are exact.
The resulting bounds apply to the full and truncated bands, with
either orientation. No number of returns occurs in the constants.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.BandLimit Finset

variable {i : Label} {K M a n : ℕ} {E : Label → ℕ → Prop}
    {δ B c C η ε : ℝ} {S₀ H : ℕ → ℝ} {e : ℕ → ℕ} {u : Plane}
    {f U : ℕ → Op} {g : ℕ → ℝ} {p : ℕ → ℕ} {v : ℕ → Plane} {w : ℕ → Row}
    {T : Label → ℕ → Op} {α : Label → ℕ → Plane} {β : Label → ℕ → Row}

def halfCount (K : ℕ) := 2*(4*K+3)

/-- Quantitative approximation by a chronological comparison product. -/
def BandApprox (U f : ℕ → Op) (p : ℕ → ℕ) (a n : ℕ) (B c ε : ℝ) : Prop :=
  ProductBound U (p a) (p (a+n)) B ∧
  c ≤ ‖segment f a n‖ ∧ ‖travel U (p a) (p (a+n)) - segment f a n‖ ≤ ε

/-- Combine the actual elliptic halves, normalized hyperbolic
approximations and the scalar tests. The pairing of the incoming and
outgoing hyperbolic factors at one and the same mark is a separate
hypothesis from the transverse test between distinct marks. -/
theorem band_from_tests
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hB : 1 ≤ B)
    (hcost : δ*B^2 ≤ η) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hp : Pass K E M (pathScore S₀ H e α β T) η)
    (hyp : ∀ j, j/2 ∈ retained K M i → E i (halfMark j) →
      f j = rank (v j) (w j) ∧ δ ≤ ‖rank (v j) (w j)‖ ∧ ‖v j‖ ≤ B ∧ ‖w j‖ ≤ B)
    (ell : ∀ j, j/2 ∈ retained K M i → ¬E i (halfMark j) →
      Lower δ (f j) ∧ f j = travel (T i) (halfCut S₀ H e j) (halfCut S₀ H e (j+1)))
    (hout : ∀ m, m ∈ retained K M i → E i m →
      v (2*m) = T i (outCut S₀ H e m) (α i m))
    (hin : ∀ m, 0 < m → m-1 ∈ retained K M i → E i m → w (2*m-1) = β i m)
    (pair : ∀ m, 0 < m → m-1 ∈ retained K M i → m ∈ retained K M i → E i m →
      η ≤ |w (2*m) (v (2*m-1))|)
    (partial_bound : ∀ j, j/2 ∈ retained K M i →
      ProductBound (scaled (T i) g) (halfCut S₀ H e j) (halfCut S₀ H e (j+1)) B)
    (approx : ∀ j, j/2 ∈ retained K M i →
      ‖travel (scaled (T i) g) (halfCut S₀ H e j) (halfCut S₀ H e (j+1)) - f j‖ ≤ ε)
    (hn : n ≤ halfCount K)
    (cov : ∀ j, a ≤ j → j < a+n → j/2 ∈ retained K M i) :
    BandApprox (scaled (T i) g) f (halfCut S₀ H e) a n (B^halfCount K)
      (δ^(2*halfCount K)) (chainCost B (halfCount K) * ε) := by
  have hb := fun j hj hk => partial_bound j (cov j hj hk)
  exact ⟨(ProductBound.chain hB hb).mono (pow_le_pow_right₀ hB hn),
    (pow_le_pow_of_le_one hδ.le hδ' (Nat.mul_le_mul_left 2 hn)).trans
      (chain_from_tests hδ hδ' hcost hp hyp ell hout hin pair cov),
    grouped_change hB hε hε' hn (halfCut_mono ..) hb (fun j hj hk => approx j (cov j hj hk))⟩

/-- Direction estimates on a past band, including an empty initial band. -/
theorem BandApprox.past (h : BandApprox (scaled U g) f p a n B C ε)
    (hmono : Monotone p) (hu : ‖u‖ = 1) (hg : ∀ j, 1 ≤ |g j|)
    (hc : 0 < c) (hε : 0 ≤ ε) (hc' : c + 2*ε ≤ C)
    (hd : n ≠ 0 → defect (segment f a n) u = 0) :
    let N := p (a+n) - p a
    let F := shift U (p a)
    let d := magnitude (shift g (p a))
    ScaledBound F d N B ∧ Pull F d N u c ∧ ‖prepared F N u N - u‖ ≤ ε / c := by
  obtain ⟨hb,hn,herr⟩ := h
  have hst := hmono (Nat.le_add_right a n)
  refine ⟨hb.past hst,?_⟩
  by_cases hz : n = 0
  · subst n
    simp only [Nat.add_zero,Nat.sub_self,segment_zero,norm_one] at hn ⊢
    obtain ⟨hp,he⟩ := pull_axis_empty (shift U (p a)) (magnitude (shift g (p a))) hu
      (by linarith : c ≤ 1)
    refine ⟨hp,?_⟩
    rw [he,sub_self,norm_zero]
    positivity
  · refine pull_axis_of_model hu (fun _ => hg _) hc (hc'.trans hn) (hd hz) ?_
    rw [scaled_shift,segment_shift,Nat.add_zero]
    exact herr

/-- Direction estimates on a truncated future band by reversing the
chronological product. The tests in band_from_tests retain their order. -/
theorem BandApprox.future (h : BandApprox (scaled U g) f p a n B C ε)
    (hmono : Monotone p) (hu : ‖u‖ = 1) (hg : ∀ j, 1 ≤ |g j|)
    (hc : 0 < c) (hε : 0 ≤ ε) (hc' : c + 2*ε ≤ C)
    (hd : n ≠ 0 → defect (adjugate (segment f a n)) u = 0) :
    let N := p (a+n) - p a
    let F := reverseOp U (p (a+n))
    let d := magnitude (mirror g (p (a+n)))
    ScaledBound F d N B ∧ Pull F d N u c ∧ ‖prepared F N u N - u‖ ≤ ε / c := by
  obtain ⟨hb,hn,herr⟩ := h
  have hst := hmono (Nat.le_add_right a n)
  refine ⟨hb.future hst,?_⟩
  by_cases hz : n = 0
  · subst n
    simp only [Nat.add_zero,Nat.sub_self,segment_zero,norm_one] at hn ⊢
    obtain ⟨hp,he⟩ := pull_axis_empty (reverseOp U (p a)) (magnitude (mirror g (p a))) hu
      (by linarith : c ≤ 1)
    refine ⟨hp,?_⟩
    rw [he,sub_self,norm_zero]
    positivity
  · have hl := (hc'.trans hn).trans_eq (norm_adjugate _).symm
    refine pull_axis_of_model hu (fun _ => hg _) hc hl (hd hz) ?_
    rw [scaled_reverse,segment_reverse _ (by omega),Nat.zero_add,
      Nat.sub_sub_self hst,norm_adjugate_sub]
    exact herr

end Kirchhoff.Weights.Phase
