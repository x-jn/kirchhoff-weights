module

public import Unified.PacketForecastFrame

@[expose] public section

/-!
# Uniform rate and damping bounds on all retained packets

The two spare generations pay the enlargement from a marked
frequency to its entire ball. The admissible width K is unchanged.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Cascade (Label activeAt)
open Stage MeasureTheory Finset
open Weights.Cluster (Param Band spectralParam)
open Damping.Waits (freq_pos freq_mono freq_add err cutoff old_ratio_small)
open Damping.Transfer (slowThreshold slowThreshold_pos slow_of_threshold)

local notation "λ₀" => Damping.Waits.freq

variable {a R β B L C D α : ℝ} {U S H : ℕ → ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {K M : ℕ} {i : Label}
    {r : Label → ℝ} {σ : Label → Param}

variable {b : Scale σ r} (hb : Frame b a R β K M ω γ)
include hb

theorem old_freq (h : EdgeBox a R β B L C U S H ω γ M)
    (hi : i ∈ oldLabels K M) (hR : 4*L ≤ R) (hR' : 2 ≤ (a^2-1)*R)
    (hD : 0 < D) (hK : B * a⁻¹ ^ K ≤ slowThreshold D) (q : Band (σ i) (r i)) :
    Weights.Old.Period.Slow (2*D) (freq b q.val) ∧
    freq b q.val ≤ envelope a R B M i := by
  have hw := h.schedule
  have ho := old_mem hi
  have hp : 0 < q.val.1 := (band_lower h ho hR (hb.fibre q)).1
  have hu : q.val.1 ≤ B*a^2 * λ₀ R a i.1 := band_upper h ho hR' (hb.fibre q)
  have he : freq b q.val = q.val.1 / λ₀ R a (M/4) := by
    rw [freq,hb.clock,div_eq_mul_inv]
  rw [he]
  have hf := freq_pos hw.rpos hw.apos (M/4)
  refine ⟨slow_of_threshold hD (div_pos hp hf)
    (old_ratio_small (l := i.1+2) hw.rpos hw.growth (slowThreshold_pos hD) hK
      (by have := mem_old.mp hi; omega) ?_),div_le_div_of_nonneg_right hu hf.le⟩
  rw [freq_add]
  exact hu.trans_eq (by ring)

theorem old_drag (h : EdgeBox a R β B L C U S H ω γ M)
    (hi : i ∈ oldLabels K M) (q : Band (σ i) (r i)) :
    |drag b q.val| ≤ err U R a (M/4) := by
  have hw := h.schedule
  have ho := old_mem hi
  have he := mem_old.mp hi
  have hh := band_snd h ho (hb.fibre q) ((h.hi i ho).trans
    (mul_le_mul_of_nonneg_left (freq_mono hw.rpos.le hw.growth.le
      (show i.1 ≤ M/4 by omega)) (zero_le_one.trans h.box)))
  have hf := (inv_pos.mpr (freq_pos hw.rpos hw.apos (M/4))).le
  rw [drag,hb.clock]
  rw [abs_div,abs_mul,abs_of_nonneg hf,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hf)
    (show (0:ℝ)≤2 by norm_num)).trans_eq (by rw [err,div_eq_mul_inv (U _)]; ring)

omit hb in
theorem envelope_sum (h : Schedule a R U S H)
    (hm : (B*a^2) * ∑ i ∈ oldLabels K M, moment a R α S 1 4 i.1 ≤ 1) :
    ∑ i ∈ oldLabels K M, envelope a R B M i * sizes α S i ^ 4 ≤ err U R a (M/4) := by
  have hf := inv_pos.mpr (freq_pos h.rpos h.apos (M/4))
  refine le_trans ?_ (Damping.Waits.clock_le_err h.rpos h.growth h.one (M/4))
  refine le_trans ?_ (mul_le_of_le_one_left hf.le hm)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [envelope,div_eq_mul_inv,moment,pow_one,
    show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  unfold sizes
  ring

theorem edge_data (h : EdgeBox a R β B L C U S H ω γ M)
    (hD : Real.exp 1 ≤ D) (hK : B * a⁻¹ ^ K ≤ slowThreshold D)
    (hsmall : (2*L * total a R U H)^2 ≤ (2*D)⁻¹)
    (hR : 4*L ≤ R) (hR' : 2 ≤ (a^2-1)*R) (hα : 0 < α)
    (hm : ∑ i ∈ oldLabels K M, moment a R α S 0 4 i.1 ≤ 1)
    (hv : (B*a^2) * ∑ i ∈ oldLabels K M, moment a R α S 1 4 i.1 ≤ 1) :
    Data b D (err U R a (M/4)) (sizes α S) (envelope a R B M) := by
  have hd := (Real.exp_pos _).trans_le hD
  have ho {i : Label} (hi : i ∈ b.old) : i ∈ oldLabels K M := hb.old ▸ hi
  refine ⟨hD,(h.schedule.errpos _).le,
    fun _ hi q => (band_lower h (old_mem (ho hi)) hR (hb.fibre q)).1,
    fun _ hi q => (old_freq hb h (ho hi) hR hR' hd hK q).1,
    fun _ hi q => band_shear h (old_mem (ho hi)) hR (hb.fibre q) hsmall,
    fun _ hi q => old_drag hb h (ho hi) q,
    fun _ hi q => (old_freq hb h (ho hi) hR hR' hd hK q).2,
    fun _ _ => cutoff_le_one h.schedule hα _,?_,?_⟩
  · rw [hb.old]
    simp only [moment,pow_zero,one_mul,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hm
    exact hm
  · rw [hb.old]
    exact envelope_sum h.schedule hv

end Kirchhoff.Unified.Forecast.Packet
