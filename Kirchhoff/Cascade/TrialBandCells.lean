module

public import Kirchhoff.Cascade.TrialBandCost
public import Kirchhoff.Cascade.BandCells
public import Kirchhoff.Cascade.FarMatching

@[expose] public section

set_option linter.concreteInstances false

/-!
# Perturbing the passive transfer of every trial cell

A bound on the error of one return or central flight is summed over at most
`11 H` cells per edge. Each side of a band contains at most `4 K + 3` edges.
The resulting bound is uniform in the terminal cutoff and the trial table.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Directions BandTransport Filter Finset

variable {N K : ℕ} {w : ℕ → ℕ} {T : ℕ → Mode N → Transfer}
  {p : HalfStay.Route} {ξ c D κ : ℝ}

/-- The chronological error budget on one passive edge of a finite trial. -/
def CellError (p : HalfStay.Route) (K : ℕ) (w : ℕ → ℕ)
    (T : ℕ → Mode N → Transfer) (ξ : ℝ) : Prop :=
  ∀ m < 4*N, ∀ i : Mode N, m ∈ bands K i.val →
    (∑ j ∈ range (length w m),
      ‖factors (fun k => T k i) (offset w m) j - cell p w i.val m j‖) ≤ ξ / (4 * (K : ℝ) + 3)

/-- The ideal reference and the trial meet at the same outer stamp. -/
theorem outerStamp_eq (s : Node N w) (i : Mode N) (K : ℕ) :
    outerStamp K s i = offset w (outer K N i.val (switchSide s)) := by
  by_cases h : index s = 0 <;> simp [outerStamp, switchSide, h, outer]

theorem CellError.band (h : CellError p K w T ξ) (hξ : 0 ≤ ξ) : BandError p K w T ξ := by
  intro s hs i ha he
  have hcount (d : BandSide) :
      (∑ m ∈ (match d with | .past => pastBand K i.val | .future => futureBand K N i.val),
        ∑ j ∈ range (length w m),
          ‖factors (fun k => T k i) (offset w m) j - cell p w i.val m j‖) ≤ ξ := by
    let F := match d with | .past => pastBand K i.val | .future => futureBand K N i.val
    have hF : F ⊆ trimBands K N i.val := by
      rw [trimBands, ite_eq_left (mem_allLabels.mp i.property)]
      cases d <;> simp only [F]
      · exact subset_union_left
      · exact subset_union_right
    have hcard : F.card ≤ 4*K+3 := by
      cases d <;> simp only [F]
      · exact (past_card_le ..).trans (Nat.le_add_right _ _)
      · exact future_card_le ..
    refine le_trans (b := ∑ _m ∈ F, ξ / (4 * (K : ℝ) + 3)) ?_ ?_
    · apply sum_le_sum
      intro m hm
      have hm' := (mem_trim_iff ..).mp (hF hm)
      exact h m hm'.2.1 i hm'.2.2
    · rw [sum_const, nsmul_eq_mul]
      have hb : (F.card : ℝ) ≤ 4 * (K : ℝ) + 3 := by exact_mod_cast hcard
      exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ξ / (4 * (K : ℝ) + 3))).trans_eq
        (mul_div_cancel₀ _ (by positivity))
  rw [outerStamp_eq, endpoint_stamp hs, switch_mark hs ha he]
  exact (error_band p w K N i.val (switchSide s) (fun k => T k i)).trans_le (hcount _)

/-- A pointwise estimate in the normalized frequency of the edge suffices,
with a single threshold before all truncations and all trial inputs. -/
theorem eventually_cellError [Kirchhoff.Cascade.Growth] (p : HalfStay.Route) (K : ℕ) (hκ : 0 < κ) (hk : Growth.rate ≤ κ) (hξ : 0 < ξ)
    (hD : 0 ≤ D) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} {w : ℕ → ℕ} {T : ℕ → Mode N → Transfer},
      Parameters.Waits K J w →
      (∀ s t : Node N w, Step s t → ∀ i : Mode N, edge s ∈ bands K i.val →
        ‖ofPairOp (T (stamp s) i).toContinuousLinearMap - cell p w i.val (edge s) (index s)‖ ≤
          D * δ κ J (gen s)) → CellError p K w T ξ := by
  have hpos : 0 < 11 * (D+1) := by positivity
  filter_upwards [Gaussian.H_delta_small hκ hk
    (show 0 < ξ / (4 * (K : ℝ) + 3) / (11 * (D+1)) by positivity)] with J hJ
  intro N w T hw hstep m hm i hi
  have hd : 0 ≤ δ κ J (m/4) := (Real.exp_pos _).le
  refine le_trans (b := ∑ _j ∈ range (length w m), D * δ κ J (m/4)) ?_ ?_
  · apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    exact hstep (node hm hj'.le) (node hm hj') ⟨rfl, rfl⟩ i hi
  · rw [sum_const, card_range, nsmul_eq_mul]
    refine (mul_le_mul (hw.steps m)
      (mul_le_mul_of_nonneg_right (show D ≤ D+1 by linarith) hd)
      (mul_nonneg hD hd) ((Nat.cast_nonneg _).trans (hw.steps m))).trans ?_
    rw [show 11 * H J (m/4) * ((D + 1) * δ κ J (m/4)) =
      H J (m/4) * δ κ J (m/4) * (11 * (D+1)) by ring]
    exact (le_div_iff₀ hpos).mp (hJ _)

/-- The transfer on the actual trial input automatically has determinant one.
Only the local chronological errors and the ideal direction need checking. -/
theorem uniform_trial_cost (hK : 0 < K) (hp : p.Returns K) (hf : (p.recorded K).Finite)
    (hc : 0 < c) (hc' : c ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ ξ : ℝ, 0 < ξ ∧
      ∀ {N : ℕ} {w : ℕ → ℕ} {U β E : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
        {time : Table N w Pair → Node N w → ℝ} {x : Table N w Pair}
        {v : Node N w → Mode N → Plane},
      Parameters.BandEstimates p.model p.transfer p.multiplier K w c U ξ →
      SwitchDirections p v → CellError p K w (trialTransfer β E ω σ time x) ξ →
      BandCost K (trialTransfer β E ω σ time x) v C ∧
      ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
        ‖boundaryRow K (trialTransfer β E ω σ time x) s i (v s i) - normal 1 (v s i)‖ ≤ η := by
  obtain ⟨C, hC, h⟩ := uniform_bandCost hK hp hf hc hc'
  refine ⟨C, hC, ?_⟩
  intro η hη
  obtain ⟨ξ, hξ, hcost⟩ := h η hη
  refine ⟨ξ, hξ, ?_⟩
  intro N w U β E ω σ time x v hband hv herr
  exact hcost hband (trialTransfer_det β E ω σ time x) hv (herr.band hξ.le)

end Kirchhoff.Cascade.Trial
