module

public import Weights.PhaseAtoms

@[expose] public section

/-!
# Constants for preparation of the two passive bands

The input to the product estimate is the error of a normalized return
product on one half-stay. Its required accuracy is fixed before the
counts and the stage. Only the width of the band enters the power loss.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.BandLimit Cascade.PassiveRoute Finset

variable {r : HalfStay.Route} {K M a n : ℕ} {i : Label} {B A ε η θ : ℝ}
    {S H g : ℕ → ℝ} {e : ℕ → ℕ} {T : Label → ℕ → Op}

def factorBound (A B : ℝ) := max (A^2) (A*B)

def factorMargin (A B η : ℝ) :=
  min 1 (min A⁻¹ (min (((A*B)⁻¹)^2) (η/(factorBound A B)^2)))

def preparedBound (K : ℕ) (A B : ℝ) :=
  factorBound A B ^ halfCount K

def preparedMargin (K : ℕ) (A B η : ℝ) :=
  factorMargin A B η ^ (2*halfCount K) / 2

def preparedError (K : ℕ) (A B ε : ℝ) :=
  chainCost (factorBound A B) (halfCount K) * (A*ε)

theorem factorBound_one (hA : 1 ≤ A) (B : ℝ) : 1 ≤ factorBound A B :=
  le_max_of_le_left (one_le_pow₀ hA)

theorem factorMargin_pos (hA : 1 ≤ A) (hB : 1 ≤ B) (hη : 0 < η) :
    0 < factorMargin A B η := by
  have := zero_lt_one.trans_le hA
  have := zero_lt_one.trans_le hB
  have := zero_lt_one.trans_le (factorBound_one hA B)
  unfold factorMargin
  positivity

theorem preparedBound_one (K : ℕ) (hA : 1 ≤ A) (B : ℝ) : 1 ≤ preparedBound K A B :=
  one_le_pow₀ (factorBound_one hA B)

theorem preparedMargin_pos (K : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hη : 0 < η) :
    0 < preparedMargin K A B η := by
  have := factorMargin_pos hA hB hη
  unfold preparedMargin
  positivity

theorem chainCost_pos (K : ℕ) (hA : 1 ≤ A) (B : ℝ) :
    0 < chainCost (factorBound A B) (halfCount K) := by
  have := zero_lt_one.trans_le (factorBound_one hA B)
  have hK : 0 < halfCount K := by unfold halfCount; omega
  unfold chainCost
  positivity

/-- A single positive threshold for the hyperbolic half-stay error. -/
theorem half_accuracy (K : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hη : 0 < η)
    (hθ : 0 < θ) :
    ∃ ε : ℝ, 0 < ε ∧ A * ε ≤ 1 ∧
      2 * preparedError K A B ε ≤ preparedMargin K A B η ∧
      preparedError K A B ε / preparedMargin K A B η ≤ θ := by
  let c := preparedMargin K A B η
  let C := chainCost (factorBound A B) (halfCount K)
  have ha := zero_lt_one.trans_le hA
  have hc : 0 < c := preparedMargin_pos K hA hB hη
  have hC : 0 < C := chainCost_pos K hA B
  let D := min (c/2) (θ*c)
  have hD : 0 < D := lt_min (by positivity) (by positivity)
  let ε := min (1/A) (D/(C*A))
  have hu : C*(A*ε) ≤ D := by
    rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < C*A)).mp (min_le_right ..)
  refine ⟨ε,lt_min (by positivity) (by positivity),?_,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ha).mp (min_le_left ..)
  · change 2 * (C*(A*ε)) ≤ c
    linarith [hu.trans (min_le_left (c/2) (θ*c))]
  · exact (div_le_iff₀ hc).mpr (hu.trans (min_le_right ..))

def Adjacent (r : HalfStay.Route) (K : ℕ) (η : ℝ) : Prop :=
  ∀ i j, Gap (bands K) r.H i j (j+1) → 4*η ≤ |r.model.w i (j+1) (r.model.v i j)|

def RoutePass (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (T : Label → ℕ → Op) (K M : ℕ) (η : ℝ) : Prop :=
  Pass K r.H M (pathScore S H e (beforeFlight r) (incoming r) T) η

/-- Chronological estimate in the normalization of the actual route. -/
theorem HalfEstimates.band (h : HalfEstimates r S H e T K M i g A ε)
    (ht : LocalBounds r S H e K M T A) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hend : EndpointBounds r K B) (hη : 0 < η) (hadj : Adjacent r K η)
    (hpass : RoutePass r S H e T K M η)
    (hε : 0 ≤ ε) (hε' : A*ε ≤ 1) (hn : n ≤ halfCount K)
    (cov : ∀ j, a ≤ j → j < a+n → j/2 ∈ retained K M i) :
    BandApprox (scaled (T i) g) (comparison r S H e T i) (halfCut S H e) a n
      (preparedBound K A B) (factorMargin A B η ^ (2*halfCount K))
      (preparedError K A B ε) := by
  let δ := factorMargin A B η
  have haa := zero_lt_one.trans_le hA
  have hbb := factorBound_one hA B
  have hbb' := zero_lt_one.trans_le hbb
  have hδ : 0 < δ := factorMargin_pos hA hB hη
  have h₁ : δ ≤ A⁻¹ := (min_le_right ..).trans (min_le_left ..)
  have h₂ : δ ≤ ((A*B)⁻¹)^2 :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have h₃ : δ * (factorBound A B)^2 ≤ η :=
    (le_div_iff₀ (by positivity)).mp
      ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  refine band_from_tests (v := imageAt r S H e T i) (w := r.model.w i) hδ
    (min_le_left ..) hbb h₃ (mul_nonneg haa.le hε) hε' hpass ?_ ?_
    (fun m _ _ => image_even ..) (fun _ _ _ _ => rfl)
    (fun _ ha hi hj hh => shared_pair hadj hη S H e T ha hi hj hh)
    (fun _ hj => (h.glue ht hA hε hj).1.mono (le_max_left ..))
    (fun _ hj => (h.glue ht hA hε hj).2) hn cov
  · intro j hj hh
    obtain ⟨hl,hv,hw⟩ := ht.comparison_hyperbolic hA hB hend hj hh
    exact ⟨by rw [comparison,ite_eq_left hh],h₂.trans hl,le_max_of_le_right hv,
      le_max_of_le_right hw⟩
  · intro j hj hh
    obtain ⟨hl,hf⟩ := ht.comparison_elliptic hA hj hh
    exact ⟨hl.mono h₁,hf⟩

end Kirchhoff.Weights.Phase
