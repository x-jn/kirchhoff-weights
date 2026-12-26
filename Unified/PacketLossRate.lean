module

public import Weights.ClusterSignal
public import Unified.StageLossNew

@[expose] public section

/-!
# Rates for one continuous spectral packet

The pointwise bounds only need to hold almost everywhere for the
spectral law. The asserted inequalities do not use positivity of
the drag at points outside that support.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.PacketLoss

open Weights.Cluster
open MeasureTheory (Measure IsProbabilityMeasure)

def density (d v : ℝ) := 4 * d * v^2

section
variable {d d' v w D V e b : ℝ}

theorem density_bound (hd : |d| ≤ D) (hv : |v| ≤ V) :
    |density d v| ≤ 4 * D * V^2 := by
  rw [density,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num),abs_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num))
    (pow_le_pow_left₀ (abs_nonneg _) hv _) (sq_nonneg _)
    (mul_nonneg (by norm_num) ((abs_nonneg _).trans hd))

theorem density_diff (hd : |d| ≤ D) (hv : |v| ≤ V) (hw : |w| ≤ V)
    (he : abs (|v| - |w|) ≤ e) :
    |density d v - density d w| ≤ 8 * D * V * e := by
  have h : density d v - density d w = 4 * d * (|v| + |w|) * (|v| - |w|) := by
    unfold density
    rw [mul_assoc (4*d), ← sq_sub_sq, sq_abs, sq_abs]
    ring
  have hn := (abs_nonneg _).trans hd
  have hp := (abs_nonneg _).trans hv
  rw [h,abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num),
    abs_of_nonneg (add_nonneg (abs_nonneg v) (abs_nonneg w))]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4))
    (add_le_add hv hw) (by positivity) (by positivity)) he
    (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem density_tilt (hd : |d| ≤ D) (hv : |v| ≤ V) (hw : |w| ≤ V)
    (he : |v-w| ≤ e) (hb : |d-d'| ≤ b) :
    |density d v - density d' w| ≤ 8 * D * V * e + 4 * b * V^2 := by
  refine (abs_sub_le _ (density d w) _).trans
    (add_le_add (density_diff hd hv hw ((Loss.magnitudes ..).trans he)) ?_)
  rw [show density d w - density d' w = density (d-d') w by unfold density; ring]
  exact density_bound hb hw

end

section
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (p : C(Ω,Pair)) (v w : C(Ω,ℝ)) {M s : ℝ}

def rate := 2 * average ν (second p * (v * v))

theorem rate_mean :
    ∃ f : C(Ω,ℝ), rate ν p v = average ν f ∧
      ∀ q, f q = density ((p q).2/2) (v q) := by
  refine ⟨(2:ℝ) • (second p * (v * v)),?_,?_⟩
  · rw [map_smul,smul_eq_mul,rate]
  intro q
  change 2 * ((p q).2 * (v q * v q)) = _
  unfold density
  ring

theorem rate_bound (h : ∀ᵐ q ∂ν, |density ((p q).2/2) (v q)| ≤ M) :
    |rate ν p v| ≤ M := by
  obtain ⟨f,hf,hq⟩ := rate_mean ν p v
  rw [hf]
  exact average_ae_bound _ _ (h.mono fun q he => by rw [hq]; exact he)

theorem rate_diff
    (h : ∀ᵐ q ∂ν, |density ((p q).2/2) (v q) - density ((p q).2/2) (w q)| ≤ M) :
    |rate ν p v - rate ν p w| ≤ M := by
  obtain ⟨f,hf,hq⟩ := rate_mean ν p v
  obtain ⟨g,hg,hr⟩ := rate_mean ν p w
  rw [hf,hg,← map_sub]
  refine average_ae_bound _ _ (h.mono fun q he => ?_)
  simpa only [sub_apply,hq,hr] using he

theorem rate_center
    (h : ∀ᵐ q ∂ν, |density ((p q).2/2) (v q) - s| ≤ M) :
    |rate ν p v - s| ≤ M := by
  obtain ⟨f,hf,hq⟩ := rate_mean ν p v
  have hs : average ν (ContinuousMap.const Ω s) = s := by rw [average_apply]; simp
  rw [hf, ← hs, ← map_sub]
  refine average_ae_bound _ _ (h.mono fun q he => ?_)
  simpa only [sub_apply,hq,ContinuousMap.const_apply] using he

end
end Kirchhoff.Unified.Stage.PacketLoss
