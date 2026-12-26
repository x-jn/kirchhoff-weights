module

public import Weights.PhaseDefect
public import Weights.PhasePhysical

@[expose] public section

/-!
# Preparation on the past and truncated future bands

The uniform constants in the subproduct and pull bounds are fixed
before requesting a given accuracy for the line at its inner endpoint.
A zero length band needs no hypothesis on the limiting image or kernel.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.BandLimit Cascade.PassiveRoute

variable {r : HalfStay.Route} {K M : ℕ} {i : Label} {v : Plane} {A B c ε η θ : ℝ}
    {S H g : ℕ → ℝ} {e : ℕ → ℕ} {T : Label → ℕ → Op}

def LineControl (U : ℕ → Op) (g : ℕ → ℝ) (N : ℕ) (v : Plane) (B c θ : ℝ) : Prop :=
  ScaledBound U g N B ∧ Pull U g N v c ∧ ‖prepared U N v N - v‖ ≤ θ

def BothEnds (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ)
    (i : Label) (U : ℕ → Op) (g : ℕ → ℝ) (B c θ : ℝ) : Prop :=
  (introEdge i ≤ M → ∀ v : Plane, ‖v‖ = 1 →
    (introEdge i ≠ 0 → r.model.Inner i .past v) →
    let s := pastStart S H e K i
    let t := pastStop S H e i
    LineControl (shift U s) (magnitude (shift g s)) (t-s) v B c θ) ∧
  (removeEdge i+1 ≤ M → ∀ v : Plane, ‖v‖ = 1 →
    (removeEdge i+1 < M → r.model.Inner i .future v) →
    let s := futureStart S H e i
    let t := futureStop S H e K M i
    LineControl (reverseOp U t) (magnitude (mirror g t)) (t-s) v B c θ)

theorem HalfEstimates.lines (h : HalfEstimates r S H e T K M i g A ε)
    (ht : LocalBounds r S H e K M T A) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hend : EndpointBounds r K B) (hη : 0 < η) (hadj : Adjacent r K η)
    (hpass : RoutePass r S H e T K M η) (hK : 1 ≤ K) (hg : ∀ j, 1 ≤ |g j|)
    (hε : 0 ≤ ε) (hε' : A*ε ≤ 1)
    (hsmall : 2 * preparedError K A B ε ≤ preparedMargin K A B η)
    (hθ : preparedError K A B ε / preparedMargin K A B η ≤ θ) :
    BothEnds r S H e K M i (T i) g (preparedBound K A B) (preparedMargin K A B η) θ := by
  have hc := preparedMargin_pos K hA hB hη
  have hc' : preparedMargin K A B η + 2 * preparedError K A B ε ≤
      factorMargin A B η ^ (2*halfCount K) := by
    unfold preparedMargin at *
    linarith
  have hE := mul_nonneg (chainCost_pos K hA B).le (mul_nonneg (zero_le_one.trans hA) hε)
  constructor
  · intro hi v hv hin
    obtain ⟨hn,cov⟩ := past_halves hi K
    have hle := Nat.mul_le_mul_left 2 (start_le_intro hK i)
    have hb := h.band ht hA hB hend hη hadj hpass hε hε' hn
      (a := 2*(4*(i.1-K))) (fun j hj hk => cov j hj (by omega))
    have hw := hb.past (halfCut_mono ..) hv hg hc hE hc'
      (fun hne => past_image (hin (by omega)) hv hne)
    simp only [Nat.add_sub_of_le hle,halfCut_even] at hw
    exact ⟨hw.1,hw.2.1,hw.2.2.trans hθ⟩
  · intro hi v hv hin
    obtain ⟨hn,cov⟩ := future_halves K M i
    have hle := Nat.mul_le_mul_left 2 (remove_le_end K hi)
    unfold endMark at hle
    have hb := h.band ht hA hB hend hη hadj hpass hε hε' hn
      (a := 2*(removeEdge i+1)) (fun j hj hk => cov j hj (by omega))
    have hw := hb.future (halfCut_mono ..) hv hg hc hE hc'
      (fun hne => future_kernel (K := K) (M := M) (hin (by omega)) hv hne)
    simp only [Nat.add_sub_of_le hle,halfCut_even] at hw
    exact ⟨hw.1,hw.2.1,hw.2.2.trans hθ⟩

/-- The two line estimates, with universal quantification over the
terminal mark, all labels and both arbitrary waiting scales. -/
theorem prepared_lines (hr : Prepared r K) (hK : 1 ≤ K) (hA : 1 ≤ A)
    (hη : 0 < η) (hadj : Adjacent r K η) :
    ∃ B c : ℝ, 1 ≤ B ∧ 0 < c ∧ ∀ θ : ℝ, 0 < θ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (S H : ℕ → ℝ) (e : ℕ → ℕ) (M : ℕ)
        (T : Label → ℕ → Op) (i : Label) (g : ℕ → ℝ),
      LocalBounds r S H e K M T A → RoutePass r S H e T K M η →
      (∀ j, 1 ≤ |g j|) → HalfEstimates r S H e T K M i g A ε →
      BothEnds r S H e K M i (T i) g B c θ := by
  obtain ⟨B,hB,hend⟩ := endpoint_bounds hr
  refine ⟨preparedBound K A B,preparedMargin K A B η,preparedBound_one K hA B,
    preparedMargin_pos K hA hB hη,?_⟩
  intro θ hθ
  obtain ⟨ε,hε,hε',hs,hθ'⟩ := half_accuracy K hA hB hη hθ
  exact ⟨ε,hε,fun _ _ _ _ _ _ _ ht hp hg h =>
    h.lines ht hA hB hend hη hadj hp hK hg hε.le hε' hs hθ'⟩

end Kirchhoff.Weights.Phase
