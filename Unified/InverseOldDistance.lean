module

public import Unified.StageOldShot
public import Unified.RestoreGates
public import Unified.StageLossDistance

@[expose] public section

/-!
# Reading the forecast in the distance used by the active estimate

All passive variables outside the old support are initially zero in
the model. The estimate charges one frequency power against the two
equal cutoff bounds. The sum counts both letters at a given level.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Arcs Damping.Waits Finset Real
open Damping.Transfer.Modal (cost_inactive)

variable {σ : Type} {p M K n s : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E d T L z : ℝ} {U : ℕ → ℝ}
    {x v y w : Label → ℝ → ℝ}

omit [NeZero p] in
theorem distance_of_passive
    (h : Schedule a R U c.short c.long)
    (hm : Loss.Moments a R α L c.short) (hL : 1 ≤ L) (hz : 0 ≤ z)
    (hp : ∀ i ∈ passive (M+1) n,
      amp (x i 0) (v i 0) ≤ cutoff α c.short i.1 ∧
      amp (y i 0) (w i 0) ≤ cutoff α c.short i.1 ∧
      deviation x v y w i ≤ √(cutoff α c.short i.1) * z) :
    distance (passive (M+1) n) (arcCost a R n) x v y w ≤ z := by
  have hn (l) := mul_nonneg (Damping.Waits.freq_pos h.rpos h.apos l).le (Stage.cutoff_pos α c.short l).le
  have hl := hm.nonneg
  have h₁ (i : Label) (hi : i ∈ passive (M+1) n) :
      arcCost a R n i * Damping.Arcs.envelope x v y w i * deviation x v y w i ≤
        (2*L*z) * (Damping.Waits.freq R a i.1 * cutoff α c.short i.1) := by
    obtain ⟨ha,hb,hc⟩ := hp i hi
    have he : cutoff α c.short i.1 ≤ 1 := by simpa using hm.speed {i.1}
    have hs : √(cutoff α c.short i.1) ≤ 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨zero_le_one,by simpa using he⟩
    have hd := hc.trans (mul_le_of_le_one_left hz hs)
    have hf := (Damping.Waits.freq_pos h.rpos h.apos i.1).le
    have hq := mul_le_mul (le_mul_of_one_le_left hf hL) (add_le_add ha hb)
      (envelope_nonneg x v y w i) (mul_nonneg hl hf)
    rw [arcCost,cost_inactive (mem_sdiff.mp hi).2]
    exact (mul_le_mul hq hd (deviation_nonneg _ _ _ _ _)
      ((mul_nonneg hf (envelope_nonneg _ _ _ _ _)).trans hq)).trans_eq (by ring)
  refine (sum_le_sum h₁).trans ?_
  rw [← Finset.mul_sum]
  have hh := Loss.sum_labels _ hn
    (fun i (hi : i ∈ passive (M+1) n) => mem_image_of_mem Prod.fst hi)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*L*z)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right
    (hm.scale ((passive (M+1) n).image Prod.fst)) hz]

variable {ω δ : Label → ℝ} {A J : ℝ} {g : Forecast.Start}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair}
    (Y : c.before.Shot a R β α μ E d T ω δ)
    {t : (c.forecastBox g (fun l j => c.before.state β Y.ε Y.z j l) φ
      a R α μ A J E U K (c.before.cost a R δ Y.r)).box}
    {r : Run} (hr : c.Launched a R β ω δ 1 t.val r)
    (hs : s < c.center M)

include Y hr hs in
theorem Launched.old_distance
    (h : Ready a R α U c.short c.long K)
    (hm : Loss.Moments a R α L c.short) (hL : 1 ≤ L)
    (hε : Y.ε = 1) (hn : c.owner s = n) :
    distance (passive (M+1) n) (arcCost a R n)
      (c.posAt β 1 t.val s) (c.velAt β 1 t.val s)
      (c.before.posAt β 1 Y.z s) (c.before.velAt β 1 Y.z s) ≤
      c.trialWeight a R α U K s := by
  subst n
  have ht : s < c.N := hs.trans_le (c.strict.monotone (Nat.le_succ M))
  refine distance_of_passive (c := c) h.toSchedule hm hL (h.weight_pos ..).le ?_
  intro i hi
  obtain ⟨hp,hq⟩ := Launched.forecast_passive (t := t) hr ht hi
  rw [ite_eq_left hs] at hq
  have he : (c.posAt β 1 t.val s i 0,c.velAt β 1 t.val s i 0) =
      (r.x s i 0,r.v s i 0) := ((hr s ht).2 i (mem_sdiff.mp hi).1).symm
  have ho : (c.before.posAt β 1 Y.z s i 0,c.before.velAt β 1 Y.z s i 0) =
      c.before.state β Y.ε Y.z s i :=
    (congrArg (fun ε => c.before.state β ε Y.z s i) hε).symm
  refine ⟨?_,?_,?_⟩
  · unfold amp
    rw [he]
    exact hp
  · unfold amp
    rw [ho,← previous_initial Y hs]
    exact previous_size Y hs (mem_sdiff.mp hi).2
  · change ‖(c.posAt β 1 t.val s i 0,c.velAt β 1 t.val s i 0) -
      (c.before.posAt β 1 Y.z s i 0,c.before.velAt β 1 Y.z s i 0)‖ ≤ _
    rw [he,ho]
    exact hq

include Y hs in
theorem old_energy_reading :
    |c.energyAt t.val s - c.before.energyAt Y.z s| ≤
      energyCap a A μ * c.trialWeight a R α U K s := by
  have hn : s < c.N := hs.trans_le (c.strict.monotone (Nat.le_succ M))
  rw [previous_energy Y hs.le,c.energyAt_eq t.val hn.le]
  let j : Fin (c.N+1) := ⟨s,hn.trans (Nat.lt_succ_self _)⟩
  have ht := t.property.2.2.2.1 j
  change ‖t.val.2.2 j - g.centerE c E (c.before.cost a R δ Y.r) j‖ ≤
    energyCap a A μ * c.trialWeight a R α U K s at ht
  rw [g.centerE_before _ _ _ _ hs.le,Real.norm_eq_abs] at ht
  exact ht

end Kirchhoff.Unified.Stage.Restore.Clock
