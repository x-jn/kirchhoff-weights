module

public import Damping.TransferPast
public import Damping.TransferFuture

@[expose] public section

/-!
# Simultaneous choice of the passive cutoff

The width is independent of the frequency factors, the extra outgoing
waits and stage. The only dependence on the physical frequency uses
the given lower and upper bounds in its generation.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Waits Kirchhoff.Unified.Stage
open Filter Real

variable {a R c B M r θ α ω : ℝ} {U S H : ℕ → ℝ} {j l K : ℕ}

def slowLimit (M c : ℝ) := min (slowThreshold M) (c/2)

theorem slowLimit_pos (hM : 0 < M) (hc : 0 < c) : 0 < slowLimit M c :=
  lt_min (slowThreshold_pos hM) (by positivity)

theorem old_index (hw : Schedule a R U S H) (hc : 0 < c)
    (hω : c * freq R a l ≤ ω) (hslow : ω / freq R a j ≤ slowLimit M c) :
    l < j := by
  by_contra! hj
  have h : c ≤ ω / freq R a j :=
    (le_div_iff₀ (freq_pos hw.rpos hw.apos _)).mpr
      ((mul_le_mul_of_nonneg_left (freq_mono hw.rpos.le hw.growth.le hj) hc.le).trans hω)
  linarith only [hc, h.trans (hslow.trans (min_le_right _ _))]

structure Width (a c B M r θ α : ℝ) (K : ℕ) : Prop where
  large : 2 ≤ K
  separation : 2*B < c*a^K
  unit : 1 ≤ c*a^K
  fast : Arc.threshold (2*M) ≤ c*a^K
  slow : B*a⁻¹^K ≤ slowLimit M c
  past : pastConst (2*M) a c * a⁻¹^K ≤ α / 64
  future : oldConst M r B * slowRatio a θ ^ (K+1) / (1-slowRatio a θ) ≤ α / 32

theorem Width.slow_only (hw : Width a c B M r θ α K) :
    B*a⁻¹^K ≤ slowThreshold M := hw.slow.trans (min_le_left _ _)

theorem eventually_width (ha : 1 < a) (hθ : θ < 1) (hc : 0 < c) (hB : 1 ≤ B)
    (hM : 0 < M) (hα : 0 < α) (r : ℝ) : ∀ᶠ K : ℕ in atTop, Width a c B M r θ α K := by
  filter_upwards [eventually_fast ha hc (2*M), bandwidth_eventually ha hθ hα hc
    (slowLimit_pos hM hc) B (pastConst (2*M) a c) (oldConst M r B)]
    with K hK hd
  exact ⟨hK.1, hd.1, le_trans (by linarith only [hB]) hd.1.le, hK.2, hd.2.2.2,
    hd.2.1, hd.2.2.1⟩

end Damping.Transfer
