module

public import Kirchhoff.Cascade.PassiveRoute

@[expose] public section

/-!
# The two-ended passive test

Being a bound state is defined by an inverse quadratic envelope. We
also exclude solutions tending to zero at both ends without a specified
rate. Once parabolic periods have been removed, an elliptic end has
uniformly bounded inverse products and every vanishing solution on a
hyperbolic end belongs to the exponentially decaying line.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Cascade.PassiveTransfer
open Cascade.HalfStay Cascade.Directions Cascade.Products
open Filter Module Topology

theorem elliptic_zero {A : ℕ → Directions.Op} {U : Directions.Op} {C q : ℝ} {z : Plane}
    (hU : Elliptic.Hyp U) (hdet : ∀ n, (A n).det = 1)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (he : ∀ n, ‖A n - U‖ ≤ C * q^n)
    (hz : Tendsto (fun n => segment A 0 n z) atTop (𝓝 0)) :
    z = 0 := by
  obtain ⟨D, _, hb, _⟩ := geometric_products (by positivity)
    (hU.norm_pow_le finrank_euclideanSpace_fin) hC hq hq1 he
  have h (n : ℕ) : ‖z‖ ≤ D * ‖segment A 0 n z‖ := by
    calc
      _ = ‖adjugate (segment A 0 n) (segment A 0 n z)‖ := by
        rw [inv_apply (segment_det_one hdet 0 n)]
      _ ≤ ‖adjugate (segment A 0 n)‖ * ‖segment A 0 n z‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        rw [norm_adjugate]
        exact mul_le_mul_of_nonneg_right (hb 0 n) (norm_nonneg _)
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds
    (hz.norm.const_mul D) (Eventually.of_forall h)
  simpa using hle

theorem decays_of_tendsto {d : Data} (h : Valid d) {z : Plane}
    (hz : Tendsto (fun n => segment d.A 0 n z) atTop (𝓝 0)) :
    HalfStay.Decays d.A z := by
  obtain ⟨C, q, hC, hq, hq1, he⟩ := h.tail
  by_cases hh : d.hyper
  · have ht : 2 < |Elliptic.tr d.target| := by rw [h.target_trace]; exact hh
    obtain ⟨b, _, L, hb, _, _, _, hlim, _, _, _, _, hker⟩ :=
      hyperbolic_half finrank_euclideanSpace_fin h.target_unit ht hC hq hq1 he h.det
    apply (hker z).mp
    have hzero := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (root_small hb)).smul hz
    have hc : Continuous (fun V : Directions.Op => V z) :=
      continuous_id.clm_apply continuous_const
    apply tendsto_nhds_unique ((hc.tendsto L).comp hlim)
    change Tendsto (fun n => (b⁻¹)^n • segment d.A 0 n z) atTop (𝓝 0)
    simpa only [smul_zero] using hzero
  · have ht : Elliptic.Hyp d.target := ⟨h.target_unit, h.target_trace.symm ▸
      (h.elliptic hh).elliptic⟩
    obtain rfl := elliptic_zero ht h.det hC hq hq1 he hz
    exact ⟨0, 0, le_rfl, le_rfl, zero_lt_one, by simp⟩

variable {e : Piece} {ρ : ℝ} {x v c : ℝ → ℝ}

def column (x v : ℝ → ℝ) (t : ℝ) : Plane := asPair.symm (x t, v t)

theorem evolve (hc : Continuous c) (hs : BoundStates.Solves c ρ x v) (s t : ℝ) :
    euclidean c ρ s t (column x v s) = column x v t := by
  apply asPair.injective
  rw [euclidean_apply, column, column, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, apply_solution hc hs]

theorem segment_vanishes (hc : Continuous c) (hs : BoundStates.Solves c ρ x v)
    {l : Filter ℝ} {τ : ℕ → ℝ} (hτ : Tendsto τ atTop l)
    (h : Tendsto (fun t => (x t,v t)) l (𝓝 0)) :
    Tendsto (fun n => segment (euclideanSteps c ρ τ) 0 n (column x v (τ 0)))
      atTop (𝓝 0) := by
  simp only [segment_euclidean hc, Nat.zero_add, evolve hc hs]
  simpa only [Function.comp_def, column, map_zero] using
    (asPair.symm.continuous.tendsto _).comp (h.comp hτ)

theorem zero_solution (hc : Continuous c) (hs : BoundStates.Solves c ρ x v)
    {s : ℝ} (hz : column x v s = 0) : ∀ t, x t = 0 ∧ v t = 0 := by
  intro t
  have ht := evolve hc hs s t
  rw [hz, map_zero] at ht
  have hp := congrArg asPair ht.symm
  rw [column, ContinuousLinearEquiv.apply_symm_apply, map_zero] at hp
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- The old F spectator on the G switch can be excluded from the
exceptional set using the elliptic source alone. -/
theorem left_elliptic (h : e.Regular) (htr : |Hill.trace e.P e.S ρ| < 2) :
    ρ ∉ BoundStates.exceptional e.c := by
  rintro ⟨_, x, v, hs, hx, hv, t, ht⟩
  have hl := (hx.tendsto_zero tendsto_abs_atBot_atTop).prodMk_nhds
    (hv.tendsto_zero tendsto_abs_atBot_atTop)
  obtain ⟨C, q, hC, hq, hq1, he⟩ := h.past.geometric_steps h.connection h.left h.bounded ρ
  have hu : Elliptic.Hyp (euclidean e.P ρ e.S 0) := by
    refine ⟨euclidean_det h.left _ _ _, ?_⟩
    rw [← euclidean_adjugate h.left, tr_adj (euclidean_det h.left _ _ _),
      euclidean_trace h.left h.source.le]
    exact htr
  have hz := elliptic_zero (A := euclideanSteps e.c ρ e.L) hu
    (fun _ => euclidean_det h.connection _ _ _) hC hq hq1 he
    (segment_vanishes h.connection hs (h.past.atBot h.source) hl)
  exact ht (zero_solution h.connection hs hz t).1

/-- Both limits here are ordinary limits. No rate of decay is assumed. -/
theorem no_decay (h : e.Regular) (hρ : 0 < ρ)
    (hne : ∀ out, ρ ∉ forbidden (e.mark out) (e.period out) e.c)
    (hs : BoundStates.Solves e.c ρ x v)
    (hl : Tendsto (fun t => (x t,v t)) atBot (𝓝 0))
    (hr : Tendsto (fun t => (x t,v t)) atTop (𝓝 0)) :
    ∀ t, x t = 0 ∧ v t = 0 := by
  have hp := decays_of_tendsto (h.valid true (hne true)) (z := column x v (e.L 0))
    (segment_vanishes h.connection hs (h.past.atBot h.source) hl)
  have hq := decays_of_tendsto (h.valid false (hne false)) (z := column x v (e.R 0))
    (segment_vanishes h.connection hs (h.future.atTop h.target) hr)
  have hz := h.nondecay hρ (fun he => hne true (.inr he)) _ hp
  have he : (e.data true ρ).flight (column x v (e.L 0)) = column x v (e.R 0) :=
    evolve h.connection hs _ _
  rw [he] at hz
  exact zero_solution h.connection hs (hz hq)

end Kirchhoff.Weights.Coupled
