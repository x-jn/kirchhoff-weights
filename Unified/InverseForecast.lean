module

public import Unified.InverseTrialScale
public import Unified.InverseMeasurement
public import Unified.InverseTransition

@[expose] public section

/-!
# Active rows of an actual extension box

The construction uses the old and appended parts of the forecast,
with the physical trial parameters read from each of the two charts
at a shared node. Only the appended edge pays the stepwise drift.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Weights.Inverse Cascade Cascade.UniformInverse
open Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors
open Bootstrap Restore Metric
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E η C J A L V κ ρ H B f g : ℝ}
    {U : ℕ → ℝ} {ε : ℕ → ℝ}
    {Y G : c.State} {Z : c.SideValues} {E₀ : Energy c.N}
    {X : Parameters c.m (Forecast.State Label)} {P : Reference c.m S (ℝ × ℝ)}
    {t : (c.trial a R α μ A J E U K Y Z E₀).box}
    {b : Values p} {cuts : Cuts p σ} {x : Points p σ}

namespace ActiveScale


theorem trial_shift
    (h : ActiveScale a R α μ β η C J A L V κ ρ H K W U c.short c.long)
    (hx : Clock.Models (c := c) (c.trial a R α μ A J E U K Y Z E₀) X α K)
    (hε : ∀ s ≤ c.N, |ε s| = 1) (hv : ∀ s ≤ c.N, 0 ≤ c.margin β t.val s)
    (e : Fin (M+1)) (i : c.Time e) :
    dist (c.parameters β ε t.val e i) (Clock.forecast (c := c) β X e i) ≤
      c.trialScale a R α U K e i.val * (energyCap a A μ + 1) := by
  rw [dist_comm]
  exact hx.shift (t := t) h.trial.ready h.trial.quarter h.trial.shift
    (c.matches_box c.trial_anchored t) (fun _ _ => rfl) (fun _ _ => rfl)
    (C := energyCap a A μ) (fun _ => le_rfl)
    e i (hε _ (c.stamp_le e i)) (hv _ (c.stamp_le e i))

variable (h : ActiveScale a R α μ β η C J A L V κ ρ H K W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hx : Clock.Models (c := c) (c.trial a R α μ A J E U K Y Z E₀) X α K)
    (hm : Prefix (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long) (p := c.out)
      I a R α C U Y P (Clock.forecast (c := c) β X))

    (hin : ∀ e i, Clock.forecast (c := c) β X e i ∈ closedBall (β,E) (η/2))
    (hd : EdgeDrift (Clock.forecast (c := c) β X)
      (pureWeight c.m a R U c.short c.long c.out) V)
    (hr : Regular P I α L (closedBall (β,E) η))
    (he : ExternalSize P I μ L (closedBall (β,E) η))
    (hε : ∀ s ≤ c.N, |ε s| = 1) (hv : ∀ s ≤ c.N, 0 ≤ c.margin β t.val s)

include h hp hx hm hin hd hr he hε hv in
theorem shots
    (hdom : Domains a β E f g b cuts x ρ H)
    (hn : ∀ e i, P e i (β,E) = x (c.m.kind e) i.val)
    (ho : ∀ e (i j : c.Time e), j.val = i.val+1 → ∀ q ∈ closedBall (β,E) η,
      (cuts (c.m.kind e)).F (activeParameter a f g b (c.m.kind e) q)
        i.val (P e i q) = P e j q)
    (hshift : H * (energyCap a A μ + 1) ≤ B) (hB : Real.exp α * L * V ≤ B)
    (hold : OldComparisons a f g b cuts (fun _ _ => (β,E))
      Y t.val.1 G (c.trialScale a R α U K) α B (reserve ρ H J))
    (hnew : NewComparisons a f g b cuts (c.parameters β ε t.val)
      t.val.1 G (c.trialScale a R α U K) α B) :

    Shots c.m I (derivatives β E a f g b cuts x) α (c.trialScale a R α U K)
      Y t.val.1 G H B (threshold H J) := by
  obtain ⟨hC,_,_,hL,hV⟩ := h.trial.const
  have hq := (h.trial.all (t := t) hp hx hm hin hd hr he hε hv).1
  have hin' : ∀ e i, Clock.forecast (c := c) β X e i ∈ closedBall (β,E) η :=
    fun e i => closedBall_subset_closedBall (half_le_self h.trial.room.1.le) (hin e i)
  refine trial_shots (q := Clock.forecast (c := c) β X) (q' := c.parameters β ε t.val)
    hdom h.radius h.bound hL h.pos h.tail.rate.le h.tail.gap.le h.lip hshift hB hr he hn
    (fun e i j hj => ho e i j hj _ (hin' e i))
    (mem_closedBall_self h.trial.room.1.le) hin'
    (fun e i => (mem_closedBall.mp (hin' e i)).trans h.near)
    (hm.model h.tail.toSchedule hC) t.property.1 ?_ ?_ (fun _ _ => (h.tail.weight_pos ..).le)
    ?_ ?_ (fun e _ i => h.trial_shift (t := t) hx hε hv e i) ?_ hold hnew
  · intro e i
    exact (mul_le_mul_of_nonneg_right (h.tail.err_le _) hC).trans h.prior
  · intro e i
    have hw := (h.trial.ready.weight_le (c.stamp_le e i)).trans
      (mul_le_mul_of_nonneg_left (h.tail.err_le _) (by norm_num))
    exact (mul_le_mul_of_nonneg_right hw h.pos.le).trans h.step

  · intro e he' i
    have heq : e = Fin.last M := Fin.ext he'
    subst e
    exact congrFun hm.2 i
  · intro e _ i
    exact (mem_closedBall.mp (hq e i)).trans
      (h.near.trans (scalarReserve_le h.radius h.bound hL h.pos).1)
  · intro e he' i j hj
    have hs : c.center M ≤ c.stamp e i := (congrArg c.center he').symm.trans_le (c.stamp_mem e i).1
    exact (hd e i j hj).trans (mul_le_mul_of_nonneg_right
      (Damping.Extension.radius_le_weight (r := Stage.radius a R U c.short c.long c.out)
        hs (delta_pos ..).le) hV)


include h hp hx hm hin hd hr he hε hv in
theorem ends {F G : Periods (S (p := p) (σ := σ))} {T : Bands c.m S} {κ' : ℝ}
    (hB : 0 ≤ B)
    (hB₁ : 2 * (L * (energyCap a A μ + 1)) ≤ budget H B)
    (hB₂ : 2*C + 2*L*allowance L 1 ≤ budget H B)
    (hl : ∀ k j, Block (F k j)) (hu : ∀ k j, Block (G k j))
    (hc : BandsClose c.m F G T κ')
    (hf : FixedEnds c.m I T)
    (hmodel : Aligned c.m I F G (evaluate P (Clock.forecast (c := c) β X)) Y)
    (hold : RetainedLines c.m I F G T Y
      (Stage.radius a R U c.short c.long c.out) (weight a R α U c.short c.long c.out K M)) :
    EndComparisons c.m I F G α (c.trialScale a R α U K) T Y
      (target c β ε t.val P) (budget H B) := by

  have hq := (h.trial.all (t := t) hp hx hm hin hd hr he hε hv).1
  have hin' : ∀ e i, Clock.forecast (c := c) β X e i ∈ closedBall (β,E) η :=
    fun e i => closedBall_subset_closedBall (half_le_self h.trial.room.1.le) (hin e i)
  exact transition_ends (kind := c.m.kind) h.tail.toSchedule hp h.tail.gap h.tail.external
    hr he hin' hq (h.trial_shift (t := t) hx hε hv) h.trial.const.2.2.2.1 (budget_pos h.bound hB).le
    hB₁ hB₂ hl hu hc hf (hm.model h.tail.toSchedule h.trial.const.1) hmodel hold

end ActiveScale
end Kirchhoff.Unified.Stage
