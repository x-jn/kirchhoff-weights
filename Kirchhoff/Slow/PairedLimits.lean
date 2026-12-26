module

public import Kirchhoff.Slow.PairedMatching
public import Kirchhoff.Slow.EndpointLimits
public import Kirchhoff.Slow.WordAxis

@[expose] public section

/-!
# Physical windows on the two doubled periods

The decay estimates compare every elementary hit with its corresponding
periodic shadow. A fixed translation followed by a shift through two
whole periods therefore has the prescribed limit at either end.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Filter Topology
open Cascade Itinerary Estimate Certificate Certificate.Symbolic

set_option maxRecDepth 4096

private theorem doubled_window {E : Type*} [MetricSpace E] {x y : ℤ → E}
    {l : Filter ℤ} {n : ℕ} (d i : ℤ)
    (ha : Tendsto (fun k : ℤ => |k|) l atTop)
    (ht : Tendsto (fun k : ℤ => d + k * (2 * (n:ℤ)) + i) l l)
    (hy : Function.Periodic y (n : ℤ))
    (hd : ∃ μ > 0, ∃ K ≥ 0, ∀ᶠ k in l,
      dist (x k) (y (k-d)) ≤ K * Real.exp (-μ * |(k:ℝ)|)) :
    Tendsto (fun k : ℤ => x (d + k * (2 * (n:ℤ)) + i)) l (𝓝 (y i)) := by
  obtain ⟨μ,hμ,K,_,hb⟩ := hd
  have hh : Tendsto (fun k : ℤ => |(k:ℝ)|) l atTop := by
    simpa only [Function.comp_def, Int.cast_abs] using
      (tendsto_intCast_atTop_atTop (R := ℝ)).comp ha
  have hs : Tendsto (fun k : ℤ => K * Real.exp (-μ * |(k:ℝ)|)) l (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hh.const_mul_atTop hμ)).const_mul K
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (hs.comp ht)
  filter_upwards [ht.eventually hb] with k hk
  have he : d + k * (2 * (n:ℤ)) + i - d = i + (k * 2) * n := by ring
  have hper := hy.int_mul (k * 2) i
  simp only [Int.cast_id] at hper
  rw [he,hper] at hk
  exact hk

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (j : Letter)

theorem issuer_decay :
    ∃ μ > 0, ∃ K ≥ 0, ∀ᶠ k in atBot,
      dist (D.value j .connecting k) (D.value j .issuer k) ≤
        K * Real.exp (-μ * |(k:ℝ)|) :=
  (D.solution j).issuer_physical_decay rfl rfl (Planar.nominal w.raw_bounds)
    ((D.cutoff j).issuer_zero (D.solution j))

theorem receiver_decay :
    ∃ μ > 0, ∃ K ≥ 0, ∀ᶠ k in atTop,
      dist (D.value j .connecting k) (D.value j .receiver (k - firstRight w ε j)) ≤
        K * Real.exp (-μ * |(k:ℝ)|) :=
  (D.solution j).receiver_physical_decay rfl rfl (Planar.nominal w.raw_bounds)
    ((D.cutoff j).receiver_zero (D.solution j))

theorem issuer_window (i : ℤ) :
    Tendsto (fun k : ℤ => D.value j .connecting (k * (2 * (pastHits j : ℤ)) + i))
      atBot (𝓝 (D.value j .issuer i)) := by
  have hpos := (D.issuer_shadow j).pos
  have ht : Tendsto (fun k : ℤ => 0 + k * (2 * (pastHits j : ℤ)) + i) atBot atBot := by
    apply tendsto_atBot.2
    intro z
    filter_upwards [eventually_le_atBot (min 0 (z-i))] with k hk
    have := mul_le_mul_of_nonpos_left (show 1 ≤ 2 * (pastHits j : ℤ) by omega)
      (hk.trans (min_le_left _ _))
    omega
  simpa only [zero_add] using doubled_window (x := D.value j .connecting)
    0 i tendsto_abs_atBot_atTop ht (D.issuer_periodic j) (by simpa using D.issuer_decay j)

theorem receiver_window (i : ℤ) :
    Tendsto (fun k : ℤ => D.value j .connecting
      (firstRight w ε j + k * (2 * (futureHits w ε j : ℤ)) + i))
      atTop (𝓝 (D.value j .receiver i)) := by
  have hpos := (D.receiver_shadow j).pos
  have ht : Tendsto (fun k : ℤ => firstRight w ε j + k * (2 * (futureHits w ε j : ℤ)) + i)
      atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [eventually_ge_atTop (max 0 (z - firstRight w ε j - i))] with k hk
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (futureHits w ε j : ℤ) by omega)
      ((le_max_left _ _).trans hk)
    omega
  exact doubled_window _ i tendsto_abs_atTop_atTop ht (D.receiver_periodic j) (D.receiver_decay j)

end Kirchhoff.Slow.Chain.Pattern.Paired
