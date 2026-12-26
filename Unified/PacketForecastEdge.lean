module

public import Unified.PacketForecastData
public import Unified.ForecastScale

@[expose] public section

/-!
# The measured scale of an entire packet

The true parameter of a point on the graph is
(ω, 2√β γ(ω)). Its closed recentered ball can include
negative second coordinates. The spare unit in the damping
budget controls both signs, uniformly on the ball.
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


def edge {D : Label → Param} {r : Label → ℝ} (a R β : ℝ) (K M : ℕ)
    (ν : ∀ i, Measure (Band (D i) (r i))) [∀ i, IsProbabilityMeasure (ν i)] : Scale D r :=
  ⟨β,oldLabels K M,(λ₀ R a (M/4))⁻¹,ν,fun _ => inferInstance⟩

def envelope (a R B : ℝ) (M : ℕ) (i : Label) :=
  (B * a^2) * λ₀ R a i.1 / λ₀ R a (M/4)

local notation "band" i => Band (spectralParam β γ (ω i)) (r i)

theorem band_fst (q : band i) : |q.val.1 - ω i| ≤ 2 :=
  (Forecast.fst_le (q.val - spectralParam β γ (ω i))).trans
    ((Weights.Cluster.mem_interval_iff.mp q.property).trans (Weights.Cluster.radius_le_two _))

theorem band_snd (h : EdgeBox a R β B L C U S H ω γ M) (hi : i ∈ Restore.support (M+1))
    (q : band i) {j : ℕ} (hu : ω i ≤ B * λ₀ R a j) :
    |q.val.2| ≤ 2 * U j := by
  have hh : |q.val.2 - 2 * √β * γ (ω i)| ≤ 2 :=
    (Forecast.snd_le (q.val - spectralParam β γ (ω i))).trans
      ((Weights.Cluster.mem_interval_iff.mp q.property).trans (Weights.Cluster.radius_le_two _))
  have he := Real.sqrt_le_sqrt h.upper
  rw [Real.sqrt_one] at he
  have hg := h.sign i hi
  have hr := mul_le_of_le_one_left hg he
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,hr,h.drag i hi j hu,
    hg,mul_nonneg (Real.sqrt_nonneg β) hg]

theorem band_lower (h : EdgeBox a R β B L C U S H ω γ M) (hi : i ∈ Restore.support (M+1))
    (hR : 4*L ≤ R) (q : band i) : 0 < q.val.1 ∧ λ₀ R a i.1 ≤ (2*L)*q.val.1 := by
  have hl := zero_lt_one.trans_le h.dual
  have hw := h.left i.1
  have hf := (abs_le.mp (band_fst q)).1
  have h0 : λ₀ R a i.1 ≤ (2*L)*q.val.1 := by
    linarith only [hR,hw,h.lo i hi,mul_le_mul_of_nonneg_left hf hl.le]
  exact ⟨pos_of_mul_pos_right ((freq_pos h.schedule.rpos h.schedule.apos _).trans_le h0)
    (by positivity),h0⟩

theorem band_upper (h : EdgeBox a R β B L C U S H ω γ M) (hi : i ∈ Restore.support (M+1))
    (hR : 2 ≤ (a^2-1)*R) (q : band i) :
    q.val.1 ≤ (B*a^2) * λ₀ R a i.1 := by
  have hh := h.hi i hi
  have ha : 0 ≤ a^2-1 := sub_nonneg.mpr (one_le_pow₀ h.schedule.growth.le)
  have hu : R ≤ B * λ₀ R a i.1 :=
    (h.left _).trans (le_mul_of_one_le_left (zero_le_one.trans (h.unit _)) h.box)
  linarith only [hh,(abs_le.mp (band_fst q)).2,hR,mul_le_mul_of_nonneg_left hu ha]

theorem band_shear (h : EdgeBox a R β B L C U S H ω γ M)
    (hi : i ∈ Restore.support (M+1)) (hR : 4*L ≤ R) (q : band i)
    (hsmall : (2*L * total a R U H)^2 ≤ (2*D)⁻¹) :
    (q.val.2/(2*q.val.1))^2 ≤ (2*D)⁻¹ := by
  obtain ⟨h0,hl⟩ := band_lower h hi hR q
  have hw := h.schedule
  have hf := freq_pos hw.rpos hw.apos i.1
  have hL := zero_lt_one.trans_le h.dual
  have hU := zero_le_one.trans (hw.one i.1)
  have hh : |q.val.2/(2*q.val.1)| ≤ 2*L * err U R a i.1 := by
    rw [abs_div,abs_of_pos (show 0 < 2*q.val.1 by positivity),err,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) hf]
    refine (mul_le_mul_of_nonneg_right (band_snd h hi q (h.hi i hi)) hf.le).trans ?_
    exact (mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*U i.1 by positivity)).trans_eq (by ring)
  have ht := hh.trans (mul_le_mul_of_nonneg_left (hw.err_le _) (by positivity))
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans hsmall

end Kirchhoff.Unified.Forecast.Packet
