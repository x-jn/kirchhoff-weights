module

public import Unified.StageOldData
public import Unified.StageEntry
public import Unified.StageHistory
public import Unified.RestorePassage

@[expose] public section

/-!
# Producing the old observations from a shot and a trial

Only the input state of each trial is read here. In particular,
there is no assumption that one of its end states already agrees
with the launch of the next step.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Damping.Waits Damping.Arcs Finset
open Damping.Transfer.Modal (cost cost_active)
open Loss (pad)

variable {σ : Type} {p M K s : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E d T H m : ℝ} {ω δ : Label → ℝ}
    {κ : Loss.Compact} {q : Loss.Input}
    {g : Forecast.Start}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair}
    {V ε T₀ τ w ν : ℕ → ℝ}
    (y : c.before.Shot a R β α μ E d T ω δ)
    {t : (c.forecastBox g (fun l j => c.before.state β y.ε y.z j l) φ
      a R α μ κ.leading q.J E V K (c.before.cost a R δ y.r)).box}
    {r : Run} (h : c.Launched a R β ω δ ε t.val r)
    (hr : Ready a R α V c.short c.long K)
    (hs : s < c.center M)
    (hε : |ε s| = 1) (he : y.ε s = ε s)
    (hm : 0 < m) (hx : m^2 ≤ c.margin β t.val s)

include y h hs hr hε he hm hx in
theorem old_section :
    OnSection (passive (M+1) (c.owner s)) (activeAt (c.owner s))
      (Damping.Transfer.Modal.cost a R Prod.fst (activeAt (c.owner s))) (r.x s) (r.v s)
      (pad (support M) (y.r.x s)) (pad (support M) (y.r.v s))
      (c.omitted s) m (q.J * c.trialWeight a R α V K s) := by
  have hn : s < c.N := hs.trans_le (c.strict.monotone (Nat.le_succ M))
  have hf := Launched.marked (t := t) h hn
  have hg := (previous_initial y hs (c.omitted s)).trans (c.before.state_low β y.ε y.z s)
  refine ⟨disjoint_sdiff.symm,by rw [active_card]; split <;> decide,(c.omitted_support hn).1,
    fun _ hi => cost_active hi ..,hm,congrArg Prod.fst hf,congrArg Prod.fst hg,?_,
    mul_nonneg q.hJ (hr.weight_pos ..).le,?_⟩
  · have hv : r.v s (c.omitted s) 0 = ε s * Real.sqrt (c.margin β t.val s) := congrArg Prod.snd hf
    have hu : pad (support M) (y.r.v s) (c.omitted s) 0 =
        y.ε s * Real.sqrt (c.before.margin β y.z s) := congrArg Prod.snd hg
    rw [hv,hu,he,← mul_add,abs_mul,hε,one_mul]
    exact ((Real.le_sqrt hm.le ((sq_nonneg _).trans hx)).mpr hx).trans
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (le_abs_self _))
  · intro i hi
    change ‖(r.x s i 0,r.v s i 0) -
      (pad (support M) (y.r.x s) i 0,pad (support M) (y.r.v s) i 0)‖ ≤ _
    rw [previous_initial y hs]
    exact Launched.prefix_chart (t := t) h hr q.hJ hs i hi

include y h hs hr hε hx in
theorem old_level (hω : ∀ i ∈ support M, 0 < ω i) :
    |energy (support (M+1)) β (r.x s) (r.v s) 0 -
      energy (support M) β (y.r.x s) (y.r.v s) 0| ≤
        κ.radius a μ * c.trialWeight a R α V K s := by
  have hn : s < c.N := hs.trans_le (c.strict.monotone (Nat.le_succ M))
  rw [h.initial_energy hn hε ((sq_nonneg _).trans hx),
    y.equations.energy_start y.launch y.stop hr.apos hr.rpos hω y.orientation y.root
      (show s < c.before.N from hs),previous_energy y hs.le,c.energyAt_eq t.val hn.le]
  let j : Fin (c.N+1) := ⟨s,hn.trans (Nat.lt_succ_self _)⟩
  have ht := t.property.2.2.2.1 j
  change ‖t.val.2.2 j - g.centerE c E (c.before.cost a R δ y.r) j‖ ≤
    κ.radius a μ * c.trialWeight a R α V K s at ht
  rw [g.centerE_before _ _ _ _ hs.le,Real.norm_eq_abs] at ht
  exact ht

include y h hs hr hε he hm hx in
theorem old_data (hω : ∀ i ∈ support M, 0 < ω i) (hL : 1 ≤ q.L)
    (hc : |lossLip H (T₀ s) m (ν s)| ≤ q.L)
    (hd : |durationLip H (T₀ s) m (ν s)| ≤ q.L)
    (hT : |reducedLip H (T₀ s) m (ν s)| ≤ q.L)
    (hu : Hit (T₀ s) (τ s) (w s) (ε (s+1)) (ν s) (ω (c.omitted (s+1)) / c.unit a R s)
      (r.x s (c.omitted (s+1))) (r.v s (c.omitted (s+1))) (r.D s))
    (hv : Hit (T₀ s) (τ s) (w s) (ε (s+1)) (ν s) (ω (c.omitted (s+1)) / c.unit a R s)
      (y.r.x s (c.omitted (s+1))) (y.r.v s (c.omitted (s+1))) (y.r.D s)) :
    Nonempty (c.OldData κ q a R α μ β H (T₀ s) V K ω r y.r s) := by
  have hn : s < c.N := hs.trans_le (c.strict.monotone (Nat.le_succ M))
  refine ⟨⟨m,τ s,w s,ε (s+1),ν s,hm,hL,hc,hd,hT,
    old_section y (t := t) h hr hs hε he hm hx,hu,hv,
    old_level y (t := t) h hr hs hε hx hω,
    fun _ hi => (Launched.forecast_passive (t := t) h hn hi).1,
    fun _ hi => previous_size y hs (mem_sdiff.mp hi).2,?_⟩⟩
  intro i hi
  have hp := (Launched.forecast_passive (t := t) h hn hi).2
  change ‖(r.x s i 0,r.v s i 0) -
    (pad (support M) (y.r.x s) i 0,pad (support M) (y.r.v s) i 0)‖ ≤ _
  rw [previous_initial y hs]
  rw [ite_eq_left hs] at hp
  exact hp

end Kirchhoff.Unified.Stage.Restore.Clock
