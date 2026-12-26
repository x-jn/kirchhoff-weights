module

public import Kirchhoff.Gevrey.ScaleGrowth
public import Kirchhoff.Gevrey.ScaleWeight
public import Kirchhoff.Gevrey.ShiftCompareOrders

@[expose] public section

/-!
# A finite positive spectral radius up to the blowup time

The upper bound on admissible radii follows from active packet mass and
the one-oscillator estimate on the past of that packet. The positive
radius supplied by the envelope also works for the weak terminal trace.
The argument for the upper bound concerns times strictly before the
terminal time.

The transfer from modal coordinates to physical coefficients adapts
Jianuo Xu's Analysis/Trace, 4b330a2d82b80b1d2d35148af923ff28271aed96
(CC BY 4.0), and Gevrey/FixedTerminal.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Duration (start generation)
open Terminal (packet)
open FixedTerminal (Approximation)
open Cascade.Trial.ArcTable (fixedUpper)
open scoped Topology

variable {a U V R u β E : ℝ} {L : Shift} {J W : ℕ} {d : ℕ → ℝ}
  {P : Approximation β E} {w : P.Trajectory}

theorem phi_data {p r : ℝ} {P : Approximation β E} (w : P.Trajectory)
    (h : Summable (fun n => exp (2*r*phi p (freq n)) * P.A n ^ 2)) :
    PhiData p r (w.wave 0) w.initVelocity ∧
    (∀ t ∈ Ico 0 w.endTime, PhiData p r (w.wave t) (velocity w.wave t)) ∧
    PhiData p r w.profile w.speed := by
  have ht : ∀ t ∈ Ico 0 w.endTime, PhiData p r (w.wave t) (velocity w.wave t) := by
    intro t h₁
    have h₂ := Rescale.time_mem P.hβ.1 h₁
    obtain ⟨F, hF⟩ := w.passive _ h₂
    refine (Terminal.Approximation.weighted_outside_packet
      (W := fun n => exp (2*r*phi p (freq n))) F (√β) β
      (fun _ => (Real.exp_pos _).le) h (hF _ (right_mem_Icc.mpr h₂.1))).congr ?_
    intro n
    rw [← mul_pow, FixedTerminal.Approximation.Trajectory.wave, w.modes.coeff_x h₁,
      w.modes.coeff_v h₁]
    rfl
  have h₀ : (0:ℝ) ∈ Ico 0 w.endTime := ⟨le_rfl, w.positive⟩
  have hv : velocity w.wave 0 = w.initVelocity := w.modes.velocity_eq h₀
  refine ⟨hv ▸ ht _ h₀, ht, ?_⟩
  refine (Terminal.Approximation.weighted_outside_packet
    (x := w.p) (v := w.q) (W := fun n => exp (2*r*phi p (freq n))) ∅ (√β) β
    (fun _ => (Real.exp_pos _).le) h (fun n _ => w.terminal n)).congr ?_
  intro n
  have he : ∀ᶠ t in 𝓝[<] w.endTime, t ∈ Ico 0 w.endTime := Ico_mem_nhdsLT w.positive
  obtain ⟨hx', hv'⟩ := Rescale.limits P.hβ.1 w.lim_x w.lim_v n
  have hm := w.terminal_profile.limits n
  have hf := tendsto_nhds_unique hm.1
    (hx'.congr' (he.mono fun _ h₁ => (w.modes.coeff_x h₁ n).symm))
  have hg := tendsto_nhds_unique hm.2
    (hv'.congr' (he.mono fun _ h₁ => (w.modes.coeff_v h₁ n).symm))
  rw [← mul_pow, hf, hg]

theorem phi_modes {p t r : ℝ} (ht : t ∈ Ico 0 w.endTime)
    (hs : PhiData p r (w.wave t) (velocity w.wave t)) :
    Summable (fun n => exp (2*r*phi p (freq n)) * mode w n (t / √β)) := by
  have hb := Rate.lower_pos P.hβ.1
  have ht' := Rescale.time_mem P.hβ.1 ht
  unfold PhiData at hs
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.exp_pos _).le (mode_nonneg ..)) _
    (hs.mul_left (3 / Rate.lower β))
  intro n
  rw [← mul_pow, FixedTerminal.Approximation.Trajectory.wave, w.modes.coeff_x ht,
    w.modes.coeff_v ht, mul_left_comm (3 / Rate.lower β)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (mode_upper w n ht').trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Rate.scale_pair (w.x (t/√β) n) (w.v (t/√β) n) β).1
      (by positivity : 0 ≤ 3 / Rate.lower β))
  rw [← mul_assoc, div_mul_cancel₀ _ hb.ne']

/-- Non-summability at all sufficiently large radii. This exploits
only the amount of gain to a future packet, even for a starting time
very close to the terminal time. -/
theorem Timed.phi_obstruction (h : Timed w d) (ha : 1 < a) (hL : 0 < L.x)
    (hg : 1 < a * FarSum.profile L 1) (hJ : 1 ≤ J) (hR : 0 < R) (hu : 0 < u)
    (hV : 0 < V) (hU : 0 < U)
    (hhi : P.hi = fixedUpper (H a L J) W a R u)
    (hf : ∀ j n, n ∈ packet P.slot j → V * a^j ≤ freq n ∧ freq n ≤ U * a^j) :
    ∃ r₀ > 0, ∀ r ≥ r₀, ∀ t ∈ Ico 0 w.T,
      ¬ Summable (fun n => exp (2*r*phi L.p (freq n)) * mode w n t) := by
  obtain ⟨C, hC, hgain⟩ := h.growth ha hL hg hJ hR hu hU hhi (fun j n hn => (hf j n hn).2)
  obtain ⟨c, hc, _, _, hphi⟩ := phi_compare ha hL hg hJ hV hU
  refine ⟨(C+1)/(2*c), by positivity, ?_⟩
  intro r hr t ht hs
  let Z (n : ℕ) := exp (2*r*phi L.p (freq n)) * mode w n t
  have hZ (n : ℕ) : 0 ≤ Z n := mul_nonneg (Real.exp_pos _).le (mode_nonneg ..)
  have hβ := P.hβ.1
  have hE := P.hE.1
  have hcp : C + 1 ≤ 2 * r * c :=
    ((div_le_iff₀ (by positivity : 0 < 2*c)).mp hr).trans_eq (by ring)
  have hr' : 0 < r := lt_of_lt_of_le (by positivity : 0 < (C+1)/(2*c)) hr
  have ht' : t < ∑' i, d i := by rw [← h.terminal]; exact ht.2
  have htime := (Duration.tendsto_start_tsum h.sum).eventually (eventually_gt_nhds ht')
  have hlarge := ((Real.tendsto_exp_atTop.comp (H_tendsto ha hL hg hJ)).const_mul_atTop
    (mul_pos hβ (half_pos hE))).eventually (eventually_gt_atTop (∑' n, Z n))
  obtain ⟨j, hj, hgt⟩ := (htime.and hlarge).exists
  have hp (i : ℕ) := (P.lo_pos i).trans_le (h.bounds i).1
  have hmass := (h.mass (h.start_mem j)).1
  rw [Duration.generation_start hp j] at hmass
  apply hgt.not_ge
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hβ.le)
    (Real.exp_pos (H a L J j)).le).trans
  rw [Finset.mul_sum, Finset.sum_mul]
  apply le_trans _ (hs.sum_le_tsum (packet P.slot j) (fun n _ => hZ n))
  apply Finset.sum_le_sum
  intro n hn
  have hf' := hf j n hn
  have hl := (hphi j _ hf'.1 hf'.2).1
  apply (mul_le_mul_of_nonneg_right ((mode_lower w n (start d j)).trans
    (hgain t j n ht.1 hj.le)) (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add, mul_comm (mode w n t)]
  apply mul_le_mul_of_nonneg_right _ (mode_nonneg ..)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hcp (H_nonneg a L J j),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*r)]

theorem Timed.phi_ceiling (h : Timed w d) (ha : 1 < a) (hL : 0 < L.x)
    (hg : 1 < a * FarSum.profile L 1) (hJ : 1 ≤ J) (hR : 0 < R) (hu : 0 < u)
    (hV : 0 < V) (hU : 0 < U)
    (hhi : P.hi = fixedUpper (H a L J) W a R u)
    (hf : ∀ j n, n ∈ packet P.slot j → V * a^j ≤ freq n ∧ freq n ≤ U * a^j) :
    ∃ r₀ > 0, ∀ r ≥ r₀, ¬ PhiData L.p r (w.wave 0) w.initVelocity ∧
      ∀ t ∈ Ico 0 w.endTime, ¬ PhiData L.p r (w.wave t) (velocity w.wave t) := by
  obtain ⟨r₀, hr₀, hbad⟩ := h.phi_obstruction ha hL hg hJ hR hu hV hU hhi hf
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr
  have hx (t : ℝ) (ht : t ∈ Ico 0 w.endTime) :
      ¬ PhiData L.p r (w.wave t) (velocity w.wave t) :=
    fun hp => hbad r hr _ (Rescale.time_mem P.hβ.1 ht) (phi_modes ht hp)
  have h₀ : (0:ℝ) ∈ Ico 0 w.endTime := ⟨le_rfl, w.positive⟩
  have hv : velocity w.wave 0 = w.initVelocity := w.modes.velocity_eq h₀
  exact ⟨hv ▸ hx _ h₀, hx⟩

#print axioms phi_data
#print axioms Timed.phi_ceiling

end Kirchhoff.Gevrey.Scale
