module

public import Unified.InverseForecast
public import Unified.PacketSampleBound
public import Unified.PacketSampleSource

@[expose] public section

/-!
# Active rows of the inverse for measured packet parameters

On the old part of the clock only the nominal parameter is used in
the mixed comparison. On the appended edge the parameter is read
from the probability packets of that trial. The displacement is
measured against the prescribed model, not against a pure point
reconstruction.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Weights.Inverse Cascade Cascade.UniformInverse
open Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors
open Bootstrap Restore Metric
open MeasureTheory
open Weights.Cluster (Band Packets)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E η C J A L V κ ρ H B f g : ℝ}
    {U : ℕ → ℝ} {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N}
    {P : Reference c.m S (ℝ × ℝ)} {model : Parameters c.m (ℝ × ℝ)}
    {b : Values p} {cuts : Cuts p σ} {x : Points p σ}
    {D : support (M+1) → Weights.Cluster.Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {sys : c.PacketSystem D r ν}

local notation "box₀" => c.trial a R α μ A J E U K Y Z E₀

theorem ActiveScale.packet_shots
    (h : ActiveScale a R α μ β η C J A L V κ ρ H K W U c.short c.long)
    (hm : Prefix (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long) (p := c.out)
      I a R α C U Y P model)
    (hin : ∀ e i, model e i ∈ closedBall (β,E) (η/2))
    (hd : EdgeDrift model (pureWeight c.m a R U c.short c.long c.out) V)
    (hr : Regular P I α L (closedBall (β,E) η))
    (he : ExternalSize P I μ L (closedBall (β,E) η))
    (hdom : Domains a β E f g b cuts x ρ H)
    (hn : ∀ e i, P e i (β,E) = x (c.m.kind e) i.val)
    (ho : ∀ e (i j : c.Time e), j.val = i.val+1 → ∀ q ∈ closedBall (β,E) η,
      (cuts (c.m.kind e)).F (activeParameter a f g b (c.m.kind e) q)
        i.val (P e i q) = P e j q)
    (hcap : H * (energyCap a A μ + 1) ≤ B) (hB : Real.exp α * L * V ≤ B)

    (t : (box₀).box) (stop : ℕ → Packets D r → ℝ)
    (hshift : ∀ e (i : c.Time e), dist (model e i) (sys.sourceParams t.val stop e i) ≤
      weight a R α U c.short c.long c.out K M (c.stamp e i) * (energyCap a A μ + 1))
    (hold : OldComparisons a f g b cuts (fun _ _ => (β,E))
      Y t.val.1 (c.report (sys.response t.val stop)) (box₀).w α B (reserve ρ H J))
    (hnew : NewComparisons a f g b cuts (sys.sourceParams t.val stop)
      t.val.1 (c.report (sys.response t.val stop)) (box₀).w α B) :
    Shots c.m I (derivatives β E a f g b cuts x) (box₀).α (box₀).w
      Y t.val.1 (c.report (sys.response t.val stop)) H B (threshold H J) := by
  obtain ⟨hC,_,_,hL,hV⟩ := h.trial.const
  have hq := (h.trial.packet_bound (c := c) (q := sys.sourceParams t.val stop)
    (t := t) hm hin hr hshift).1
  have hin' : ∀ e i, model e i ∈ closedBall (β,E) η :=
    fun e i => closedBall_subset_closedBall (half_le_self h.trial.room.1.le) (hin e i)
  refine trial_shots (q := model) (q' := sys.sourceParams t.val stop)
    hdom h.radius h.bound hL h.pos h.tail.rate.le h.tail.gap.le h.lip hcap hB hr he hn
    (fun e i j hj => ho e i j hj _ (hin' e i))
    (mem_closedBall_self h.trial.room.1.le) hin'
    (fun e i => (mem_closedBall.mp (hin' e i)).trans h.near)
    (hm.model h.tail.toSchedule hC) t.property.1 ?_ ?_ (fun _ _ => (h.tail.weight_pos ..).le)
    ?_ ?_ (fun e _ i => (dist_comm ..).trans_le (hshift e i)) ?_ hold hnew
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

end Kirchhoff.Unified.Stage
