module

public import Unified.ForecastPerturb

@[expose] public section

/-!
# Sum of the attenuation errors during a full candidate edge

The bound is uniform in the label and in the position of the flight.
Only one power of the number of steps is needed.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Stage Damping.Waits Finset Filter
open scoped Topology

variable {a R D : ℝ} {U S H : ℕ → ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    {K M W n : ℕ} {b : Scale Label} {ε : Label → ℝ} {i : Label}

def transferError (b : Scale Label) (p : Orbit Label) (i : Label) : ℝ :=
  ‖advance (b.ρ i) (b.tilt i) p.period -
    Real.exp (-(b.d i * p.duration)) • p.period.U (b.ρ i)‖

theorem accumulated (h : Data b D (err U R a (M/4)) ε) (hr : Schedule a R U S H)
    (hi : i ∈ b.old) (hn : n ∈ Icc (incoming S H M) (incoming S H M+W))
    (p : ℕ → Orbit Label) (hp : ∀ j < n+1+incoming S H (M+1), (p j).Regular D) :
    ∑ j ∈ range (n+1+incoming S H (M+1)), transferError b (p j) i ≤
      (attenuationCost D * (5+(W:ℝ))) * total a R U H := by
  have hc := attenuationCost_nonneg (zero_le_one.trans h.one)
  let m := n+1+incoming S H (M+1)
  let u := fun l => incoming S H l + W
  have hu : Allowed S H W u := fun _ => ⟨Nat.le_add_right ..,le_rfl⟩
  have hm : (m:ℝ) ≤ (5+(W:ℝ)) * H (M/4+1) :=
    (Nat.cast_le.mpr (show m ≤ edgeSteps S H u M from
      Nat.add_le_add (Nat.add_le_add (mem_Icc.mp hn).2 le_rfl) le_rfl)).trans (hr.edge_bound hu M).2
  have hv := h.old_damp hi
  calc
    _ ≤ ∑ _j ∈ range m, attenuationCost D * err U R a (M/4) := by
      refine sum_le_sum fun j hj => ?_
      exact (advance_attenuation (hp j (mem_range.mp hj)) hv.1).trans
        (mul_le_mul_of_nonneg_left hv.2 hc)
    _ = (m:ℝ) * (attenuationCost D * err U R a (M/4)) := by
      rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (5+(W:ℝ))*H (M/4+1) * (attenuationCost D * err U R a (M/4)) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg hc h.radius)
    _ ≤ _ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr.term_le (M/4)) (by positivity))
      exact le_of_eq (by ring)

theorem Model.transfer_total {α β E L η : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {P P' : Parameter → Orbit Label} {t : State Label} {Q : Set Parameter}
    (h : Model a R α β E D L η U S H ω γ K W M Q P P' t)
    (hr : Schedule a R U S H) (hQ : ∀ x, ‖x-(β,E)‖ ≤ η → x ∈ Q)
    (hi : i ∈ oldLabels K M) (hn : n ∈ Icc (incoming S H M) (incoming S H M+W)) :
    let g := Select.candidateStart a R β ω γ K M P P' t
    let p := fun j => mark g.P g.Q n j (g.param n j)
    ∑ j ∈ range (n+1+incoming S H (M+1)), transferError g.b (p j) i ≤
      (attenuationCost D * (5+(W:ℝ))) * total a R U H := by
  intro g p
  refine accumulated h.1 hr hi hn p ?_
  intro j hj
  have hx : g.param n j ∈ Q := hQ _ (h.2.2.2.1.paths.near n hn j hj.le)
  unfold p mark
  split
  · exact h.2.1.regular _ hx
  · exact h.2.2.1.regular _ hx

theorem transfer_total_small (h : Family a 𝒰 𝒮 ℋ) (D : ℝ) (W : ℕ) :
    Tendsto (fun R => (attenuationCost D * (5+(W:ℝ))) * total a R (𝒰 R) (ℋ R))
      atTop (𝓝 0) := by
  simpa only [mul_zero] using h.total_tendsto.const_mul (attenuationCost D * (5+(W:ℝ)))

end Kirchhoff.Unified.Forecast
