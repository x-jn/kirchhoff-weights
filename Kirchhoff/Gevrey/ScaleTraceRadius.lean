module

public import Kirchhoff.Gevrey.ScaleTrace
public import Kirchhoff.Gevrey.ScaleRadius

@[expose] public section

/-!
# An upper bound for the logarithmic radius of the terminal trace

For a packet in generation j the lower bound costs exp(C Hⱼ).
Each frequency in that packet has logarithmic weight at least c Hⱼ.
Hence the weighted mass on a single packet can be made arbitrarily
large once 2 r c ≥ C+1. This argument does not add up overlapping
packets. The physical coefficient identities use the same weak trace
as the energy gap.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Terminal (packet)
open FixedTerminal (Approximation)
open Cascade.Trial.ArcTable (fixedUpper)
open scoped Topology

variable {a U V R u β E : ℝ} {L : Shift} {J W : ℕ} {d : ℕ → ℝ}
  {P : Approximation β E} {w : P.Trajectory}

/-- A weighted series for the physical terminal trace dominates the
same series for the unscaled pair, up to a fixed positive constant. -/
theorem phi_trace_modes {p r : ℝ} (hs : PhiData p r w.profile w.speed) :
    Summable (fun n => exp (2*r*phi p (freq n)) * (w.p n ^ 2 + w.q n ^ 2)) := by
  have hb := Rate.lower_pos P.hβ.1
  unfold PhiData at hs
  apply Summable.of_nonneg_of_le (fun n => by positivity) _
    (hs.mul_left (Rate.lower β)⁻¹)
  intro n
  have he : ∀ᶠ t in 𝓝[<] w.endTime, t ∈ Ico 0 w.endTime := Ico_mem_nhdsLT w.positive
  obtain ⟨hx', hv'⟩ := Rescale.limits P.hβ.1 w.lim_x w.lim_v n
  have hm := w.terminal_profile.limits n
  have hf := tendsto_nhds_unique hm.1
    (hx'.congr' (he.mono fun _ h₁ => (w.modes.coeff_x h₁ n).symm))
  have hg := tendsto_nhds_unique hm.2
    (hv'.congr' (he.mono fun _ h₁ => (w.modes.coeff_v h₁ n).symm))
  rw [← mul_pow, hf, hg, mul_left_comm (Rate.lower β)⁻¹]
  exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hb).mpr
    (Rate.scale_pair (w.p n) (w.q n) β).1) (Real.exp_pos _).le

theorem TraceLower.trace_ceiling (h : TraceLower w (H a L J))
    (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hV : 0 < V) (hU : 0 < U)
    (hf : ∀ j n, n ∈ packet P.slot j → V * a^j ≤ freq n ∧ freq n ≤ U * a^j) :
    ∃ r₀ > 0, ∀ r ≥ r₀, ¬ PhiData L.p r w.profile w.speed := by
  obtain ⟨C, hC, hgain⟩ := h
  obtain ⟨c, hc, _, _, hphi⟩ := phi_compare ha hL hg hJ hV hU
  refine ⟨(C+1)/(2*c), by positivity, ?_⟩
  intro r hr hdata
  have hs := phi_trace_modes (w := w) hdata
  let Z (n : ℕ) := exp (2*r*phi L.p (freq n)) * (w.p n ^ 2 + w.q n ^ 2)
  have hZ (n : ℕ) : 0 ≤ Z n := by unfold Z; positivity
  have hcp : C + 1 ≤ 2 * r * c :=
    ((div_le_iff₀ (by positivity : 0 < 2*c)).mp hr).trans_eq (by ring)
  have hr' : 0 < r := lt_of_lt_of_le (by positivity : 0 < (C+1)/(2*c)) hr
  have hlarge := ((Real.tendsto_exp_atTop.comp (H_tendsto ha hL hg hJ)).const_mul_atTop
    (half_pos P.hE.1)).eventually (eventually_gt_atTop (∑' n, Z n))
  obtain ⟨j, hgt⟩ := hlarge.exists
  apply hgt.not_ge
  apply (mul_le_mul_of_nonneg_right (hgain j) (Real.exp_pos (H a L J j)).le).trans
  rw [mul_right_comm, ← Real.exp_add, Finset.mul_sum]
  apply le_trans _ (hs.sum_le_tsum (packet P.slot j) (fun n _ => hZ n))
  apply Finset.sum_le_sum
  intro n hn
  have hf' := hf j n hn
  have hl := (hphi j _ hf'.1 hf'.2).1
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hcp (H_nonneg a L J j),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*r)]

theorem Timed.common_ceiling (ht : Timed w d) (h : TraceLower w (H a L J))
    (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hu : 0 < u) (hV : 0 < V) (hU : 0 < U)
    (hhi : P.hi = fixedUpper (H a L J) W a R u)
    (hf : ∀ j n, n ∈ packet P.slot j → V * a^j ≤ freq n ∧ freq n ≤ U * a^j) :
    ∃ r₀ > 0, ∀ r ≥ r₀, ¬ PhiData L.p r (w.wave 0) w.initVelocity ∧
      (∀ t ∈ Ico 0 w.endTime, ¬ PhiData L.p r (w.wave t) (velocity w.wave t)) ∧
      ¬ PhiData L.p r w.profile w.speed := by
  obtain ⟨x, hx, h₁⟩ := ht.phi_ceiling ha hL hg hJ hR hu hV hU hhi hf
  obtain ⟨y, _, h₂⟩ := h.trace_ceiling ha hL hg hJ hV hU hf
  refine ⟨max x y, hx.trans_le (le_max_left _ _), ?_⟩
  intro r hr
  obtain ⟨hi, hv⟩ := h₁ r ((le_max_left _ _).trans hr)
  exact ⟨hi, hv, h₂ r ((le_max_right _ _).trans hr)⟩

#print axioms TraceLower.trace_ceiling
#print axioms Timed.common_ceiling

end Kirchhoff.Gevrey.Scale
