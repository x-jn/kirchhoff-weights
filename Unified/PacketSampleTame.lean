module

public import Unified.PacketSampleBound
public import Unified.PacketSampleSwitch

@[expose] public section

/-!
# Tameness of actual source parameters

The two edges at a common node can have different readings. Their
difference depends only on the central coordinates that change role.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Restore Weights.Inverse MeasureTheory Weights.Cluster Damping.Waits Metric

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E η C J H L V κ : ℝ} {U : ℕ → ℝ}
    {P : Reference c.m EdgeTypes.S (ℝ × ℝ)} {qhat : Parameters c.m (ℝ × ℝ)}
    {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N}
    {t : (c.trial a R α μ H J E U K Y Z E₀).box}

    {D : support (M+1) → Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {k : ℕ → Packets D r → ℝ}

theorem TrialScale.packet_all
    (h : TrialScale a R α μ β η C J H L V κ K W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hm : Prefix (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long) (p := c.out)
      EdgeTypes.I a R α C U Y P qhat)
    (hin : ∀ e i, qhat e i ∈ closedBall (β,E) (η/2))
    (hd : EdgeDrift qhat (pureWeight c.m a R U c.short c.long c.out) V)
    (hr : Regular P EdgeTypes.I α L (closedBall (β,E) η))
    (he : ExternalSize P EdgeTypes.I μ L (closedBall (β,E) η))
    (hshift : ∀ e (i : c.Time e), dist (qhat e i) (g.sourceParams t.val k e i) ≤
      weight a R α U c.short c.long c.out K M (c.stamp e i) * (energyCap a H μ+1)) :
    (∀ e i, g.sourceParams t.val k e i ∈ closedBall (β,E) η) ∧
    NodeBound c.m EdgeTypes.I α (pureWeight c.m a R U c.short c.long c.out)
      (t.val.1 - evaluate P (g.sourceParams t.val k)) (coarse a μ H C J L) ∧
    2 * tameSum (pureWeight c.m a R U c.short c.long c.out)
      (g.sourceParams t.val k) t.val.1 (evaluate P (g.sourceParams t.val k)) ≤ κ := by
  obtain ⟨hq,hy⟩ := h.packet_bound (t := t) hm hin hr hshift
  refine ⟨hq,hy,?_⟩
  obtain ⟨hC,hJ,hH,hL,hV⟩ := h.const
  have hβ := h.shift.2.2.1
  have hμ := h.ready.alpha.trans h.calm.1.gap
  have hD := hC.trans (coarse_ge h.ready.apos hμ hH hJ hL C)
  have hZ := add_nonneg (cap_nonneg h.ready.apos hμ hH) zero_le_one
  have hmatch := c.matches_box c.trial_anchored t
  let j := jumpFactor (β+1) (L+1)
  have hj : 0 ≤ j := by unfold j jumpFactor; positivity
  have hjump : SwitchDrift (g.sourceParams t.val k) α j := by
    refine g.source_switch t.val k hmatch (he.weaken hL (by linarith) h.calm.1.gap.le) hy
      (fun _ _ => h.calm.1.control hD _ _) hq ?_ (by positivity) h.ready.alpha.le ?_
    · intro e i
      have hu := (mem_closedBall.mp (hq e i)).trans h.room.2
      rw [Prod.dist_eq] at hu
      have hh : |(g.sourceParams t.val k e i).1 - β| ≤ 1 :=
        (Real.dist_eq _ _).symm.trans_le (max_le_iff.mp hu).1
      rw [abs_le] at hh ⊢
      constructor <;> linarith
    intro e f hef
    change incoming c.short c.long (e.val+1) ≤ c.out f.val
    rw [← hef]
    exact (hp _).1
  have hd' := drift_from_model (c := c) h.ready hZ hd hshift
  exact (mul_le_mul_of_nonneg_left (tame_bound (kind := c.m.kind) h.calm.1 hp hL hD
    (by positivity) hj hjump hd' hy) (by norm_num : (0:ℝ) ≤ 2)).trans h.calm.2

end Kirchhoff.Unified.Stage.Bootstrap
